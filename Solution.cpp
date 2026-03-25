#include <algorithm>
#include <cmath>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <utility>
#include <vector>

using namespace std;

namespace {

constexpr double EPS = 1e-9;
constexpr double OUT_EPS_FACTOR = 1e-8;
constexpr int FLUSH_CHUNK = 64;

struct Point {
    double x = 0.0;
    double y = 0.0;

    Point() = default;
    Point(double x_, double y_) : x(x_), y(y_) {}

    Point operator+(const Point& other) const { return {x + other.x, y + other.y}; }
    Point operator-(const Point& other) const { return {x - other.x, y - other.y}; }
    Point operator*(double k) const { return {x * k, y * k}; }
    Point operator/(double k) const { return {x / k, y / k}; }
};

static inline double Dot(const Point& a, const Point& b) { return a.x * b.x + a.y * b.y; }
static inline double Cross(const Point& a, const Point& b) { return a.x * b.y - a.y * b.x; }
static inline double Cross(const Point& a, const Point& b, const Point& c) { return Cross(b - a, c - a); }
static inline double Norm2(const Point& a) { return Dot(a, a); }
static inline double Length(const Point& a) { return std::sqrt(Norm2(a)); }

struct BBox {
    double minx = std::numeric_limits<double>::infinity();
    double miny = std::numeric_limits<double>::infinity();
    double maxx = -std::numeric_limits<double>::infinity();
    double maxy = -std::numeric_limits<double>::infinity();

    void expand(const Point& p)
    {
        minx = std::min(minx, p.x);
        miny = std::min(miny, p.y);
        maxx = std::max(maxx, p.x);
        maxy = std::max(maxy, p.y);
    }

    void expand(const BBox& other)
    {
        minx = std::min(minx, other.minx);
        miny = std::min(miny, other.miny);
        maxx = std::max(maxx, other.maxx);
        maxy = std::max(maxy, other.maxy);
    }

    bool valid() const { return minx <= maxx && miny <= maxy; }
};

static inline BBox MakeBox(const Point& a, const Point& b)
{
    BBox box;
    box.expand(a);
    box.expand(b);
    return box;
}

static inline bool BoxIntersects(const BBox& a, const BBox& b)
{
    return !(a.maxx < b.minx - EPS || b.maxx < a.minx - EPS || a.maxy < b.miny - EPS
             || b.maxy < a.miny - EPS);
}

static inline bool BoxContainsPoint(const BBox& box, const Point& p)
{
    return p.x >= box.minx - EPS && p.x <= box.maxx + EPS && p.y >= box.miny - EPS
        && p.y <= box.maxy + EPS;
}

static double Distance2ToBox(const Point& p, const BBox& box)
{
    double dx = 0.0;
    if (p.x < box.minx) {
        dx = box.minx - p.x;
    } else if (p.x > box.maxx) {
        dx = p.x - box.maxx;
    }
    double dy = 0.0;
    if (p.y < box.miny) {
        dy = box.miny - p.y;
    } else if (p.y > box.maxy) {
        dy = p.y - box.maxy;
    }
    return dx * dx + dy * dy;
}

static double PolygonSignedArea(const vector<Point>& poly)
{
    double area2 = 0.0;
    const int n = static_cast<int>(poly.size());
    for (int i = 0; i < n; ++i) {
        area2 += Cross(poly[i], poly[(i + 1) % n]);
    }
    return area2 * 0.5;
}

static void EnsureCCW(vector<Point>& poly)
{
    if (PolygonSignedArea(poly) < 0.0) {
        std::reverse(poly.begin(), poly.end());
    }
}

static bool LexLessXY(const Point& a, const Point& b)
{
    if (std::fabs(a.x - b.x) > EPS) {
        return a.x < b.x;
    }
    return a.y < b.y - EPS;
}

static bool LexLessYX(const Point& a, const Point& b)
{
    if (std::fabs(a.y - b.y) > EPS) {
        return a.y < b.y;
    }
    return a.x < b.x - EPS;
}

static vector<Point> ConvexHull(vector<Point> pts)
{
    if (pts.size() <= 1) {
        return pts;
    }
    std::sort(pts.begin(), pts.end(), LexLessXY);
    pts.erase(std::unique(pts.begin(), pts.end(), [](const Point& a, const Point& b) {
                  return std::fabs(a.x - b.x) <= EPS && std::fabs(a.y - b.y) <= EPS;
              }),
              pts.end());
    if (pts.size() <= 2) {
        return pts;
    }

    vector<Point> lower, upper;
    for (const Point& p : pts) {
        while (lower.size() >= 2 && Cross(lower[lower.size() - 2], lower.back(), p) <= EPS) {
            lower.pop_back();
        }
        lower.push_back(p);
    }
    for (int i = static_cast<int>(pts.size()) - 1; i >= 0; --i) {
        const Point& p = pts[i];
        while (upper.size() >= 2 && Cross(upper[upper.size() - 2], upper.back(), p) <= EPS) {
            upper.pop_back();
        }
        upper.push_back(p);
    }

    lower.pop_back();
    upper.pop_back();
    lower.insert(lower.end(), upper.begin(), upper.end());
    EnsureCCW(lower);
    return lower;
}

static bool IsConvexPolygon(const vector<Point>& poly)
{
    const int n = static_cast<int>(poly.size());
    if (n < 3) {
        return false;
    }
    double sign = 0.0;
    for (int i = 0; i < n; ++i) {
        const double cr = Cross(poly[i], poly[(i + 1) % n], poly[(i + 2) % n]);
        if (std::fabs(cr) <= EPS) {
            continue;
        }
        if (sign == 0.0) {
            sign = cr;
        } else if (cr * sign < 0.0) {
            return false;
        }
    }
    return true;
}

static bool PointInTriangleInclusive(const Point& p, const Point& a, const Point& b, const Point& c)
{
    const double c1 = Cross(a, b, p);
    const double c2 = Cross(b, c, p);
    const double c3 = Cross(c, a, p);
    return c1 >= -EPS && c2 >= -EPS && c3 >= -EPS;
}

static vector<vector<Point>> TriangulateEarClipping(vector<Point> poly)
{
    EnsureCCW(poly);
    const int n = static_cast<int>(poly.size());
    vector<vector<Point>> triangles;
    triangles.reserve(std::max(0, n - 2));

    if (n < 3) {
        return triangles;
    }
    if (n == 3) {
        triangles.push_back(poly);
        return triangles;
    }

    vector<int> prev(n), next(n);
    vector<char> removed(n, 0);
    for (int i = 0; i < n; ++i) {
        prev[i] = (i - 1 + n) % n;
        next[i] = (i + 1) % n;
    }

    int remaining = n;
    int cur = 0;
    int guard = 0;
    while (remaining > 3 && guard < n * n * 10) {
        ++guard;
        if (removed[cur]) {
            cur = next[cur];
            continue;
        }

        const int p = prev[cur];
        const int q = next[cur];
        const Point& A = poly[p];
        const Point& B = poly[cur];
        const Point& C = poly[q];

        bool isEar = Cross(A, B, C) > EPS;
        if (isEar) {
            for (int i = 0; i < n; ++i) {
                if (removed[i] || i == p || i == cur || i == q) {
                    continue;
                }
                if (PointInTriangleInclusive(poly[i], A, B, C)) {
                    isEar = false;
                    break;
                }
            }
        }

        if (isEar) {
            triangles.push_back({A, B, C});
            removed[cur] = 1;
            next[p] = q;
            prev[q] = p;
            --remaining;
            cur = q;
        } else {
            cur = next[cur];
        }
    }

    vector<Point> last;
    last.reserve(3);
    for (int i = 0; i < n; ++i) {
        if (!removed[i]) {
            last.push_back(poly[i]);
        }
    }
    if (last.size() == 3) {
        EnsureCCW(last);
        triangles.push_back(last);
    }
    return triangles;
}

static vector<vector<Point>> DecomposeToConvexPieces(const vector<Point>& polygon)
{
    vector<Point> poly = polygon;
    EnsureCCW(poly);
    if (IsConvexPolygon(poly)) {
        return {poly};
    }
    return TriangulateEarClipping(poly);
}

static Point ClosestPointOnSegment(const Point& p, const Point& a, const Point& b)
{
    const Point ab = b - a;
    const double len2 = Norm2(ab);
    if (len2 <= EPS) {
        return a;
    }
    double t = Dot(p - a, ab) / len2;
    if (t < 0.0) {
        t = 0.0;
    } else if (t > 1.0) {
        t = 1.0;
    }
    return a + ab * t;
}

// 0 = outside, 1 = boundary, 2 = strictly inside. Polygon must be CCW convex.
static int PointInConvexStateLinear(const vector<Point>& poly, const Point& p)
{
    const int n = static_cast<int>(poly.size());
    if (n < 3) {
        return 0;
    }
    bool on_boundary = false;
    for (int i = 0; i < n; ++i) {
        const Point& a = poly[i];
        const Point& b = poly[(i + 1) % n];
        const double c = Cross(a, b, p);
        if (c < -EPS) {
            return 0;
        }
        if (std::fabs(c) <= EPS) {
            if (Dot(p - a, p - b) <= EPS) {
                on_boundary = true;
            } else {
                return 0;
            }
        }
    }
    return on_boundary ? 1 : 2;
}

static vector<Point> NormalizeConvexPolygon(vector<Point> poly)
{
    EnsureCCW(poly);
    if (poly.empty()) {
        return poly;
    }
    int id = 0;
    for (int i = 1; i < static_cast<int>(poly.size()); ++i) {
        if (LexLessYX(poly[i], poly[id])) {
            id = i;
        }
    }
    std::rotate(poly.begin(), poly.begin() + id, poly.end());
    vector<Point> out;
    out.reserve(poly.size());
    for (const Point& p : poly) {
        if (out.empty() || std::fabs(p.x - out.back().x) > EPS || std::fabs(p.y - out.back().y) > EPS) {
            out.push_back(p);
        }
    }
    if (out.size() >= 2 && std::fabs(out.front().x - out.back().x) <= EPS
        && std::fabs(out.front().y - out.back().y) <= EPS) {
        out.pop_back();
    }
    return out;
}

static vector<Point> CompressCollinear(vector<Point> poly)
{
    if (poly.size() <= 2) {
        return poly;
    }
    vector<Point> out;
    out.reserve(poly.size());
    for (const Point& p : poly) {
        while (out.size() >= 2
               && std::fabs(Cross(out[out.size() - 1] - out[out.size() - 2], p - out.back())) <= EPS) {
            out.pop_back();
        }
        out.push_back(p);
    }
    while (out.size() >= 3 && std::fabs(Cross(out[1] - out[0], out.back() - out[0])) <= EPS) {
        out.erase(out.begin());
    }
    while (out.size() >= 3
           && std::fabs(Cross(out.back() - out[out.size() - 2], out[0] - out.back())) <= EPS) {
        out.pop_back();
    }
    return out;
}

static vector<Point> MinkowskiSumConvex(vector<Point> A, vector<Point> B)
{
    A = NormalizeConvexPolygon(std::move(A));
    B = NormalizeConvexPolygon(std::move(B));
    if (A.empty() || B.empty()) {
        return {};
    }
    const int n = static_cast<int>(A.size());
    const int m = static_cast<int>(B.size());
    A.push_back(A[0]);
    A.push_back(A[1]);
    B.push_back(B[0]);
    B.push_back(B[1]);

    vector<Point> res;
    res.reserve(n + m);
    int i = 0;
    int j = 0;
    while (i < n || j < m) {
        res.push_back(A[i] + B[j]);
        const double cr = Cross(A[i + 1] - A[i], B[j + 1] - B[j]);
        if (cr >= -EPS && i < n) {
            ++i;
        }
        if (cr <= EPS && j < m) {
            ++j;
        }
    }
    return CompressCollinear(std::move(res));
}

static vector<Point> ConvexNfpCell(const vector<Point>& convexA, const vector<Point>& convexB)
{
    if (convexA.empty() || convexB.empty()) {
        return {};
    }
    if (convexA.size() * convexB.size() <= 1024) {
        vector<Point> sums;
        sums.reserve(convexA.size() * convexB.size());
        for (const Point& a : convexA) {
            for (const Point& b : convexB) {
                sums.push_back(a - b);
            }
        }
        return ConvexHull(std::move(sums));
    }

    vector<Point> negB(convexB.size());
    for (int i = 0; i < static_cast<int>(convexB.size()); ++i) {
        negB[i] = Point(-convexB[i].x, -convexB[i].y);
    }
    return MinkowskiSumConvex(convexA, std::move(negB));
}

struct ConvexEdge {
    Point a;
    Point b;
    BBox box;
};

struct ConvexPrepared {
    vector<Point> poly;
    vector<ConvexEdge> edges;

    void build(vector<Point> p)
    {
        poly = std::move(p);
        EnsureCCW(poly);
        edges.clear();
        const int n = static_cast<int>(poly.size());
        edges.reserve(n);
        for (int i = 0; i < n; ++i) {
            ConvexEdge e;
            e.a = poly[i];
            e.b = poly[(i + 1) % n];
            e.box = MakeBox(e.a, e.b);
            edges.push_back(e);
        }
    }

    int pointState(const Point& p) const
    {
        const int n = static_cast<int>(poly.size());
        if (n < 3) {
            return 0;
        }
        const Point& p0 = poly[0];
        const double c1 = Cross(poly[1] - p0, p - p0);
        const double c2 = Cross(poly[n - 1] - p0, p - p0);
        if (c1 < -EPS || c2 > EPS) {
            return 0;
        }
        if (std::fabs(c1) <= EPS) {
            return Dot(p - p0, p - poly[1]) <= EPS ? 1 : 0;
        }
        if (std::fabs(c2) <= EPS) {
            return Dot(p - p0, p - poly[n - 1]) <= EPS ? 1 : 0;
        }
        int lo = 1;
        int hi = n - 1;
        while (hi - lo > 1) {
            const int mid = (lo + hi) >> 1;
            if (Cross(poly[mid] - p0, p - p0) >= 0.0) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        const double c = Cross(poly[lo], poly[(lo + 1) % n], p);
        if (c < -EPS) {
            return 0;
        }
        if (std::fabs(c) <= EPS) {
            return 1;
        }
        return 2;
    }

    Point nearestBoundaryVector(const Point& p) const
    {
        double best_d2 = std::numeric_limits<double>::infinity();
        Point best_q;
        for (const ConvexEdge& e : edges) {
            if (Distance2ToBox(p, e.box) > best_d2 + 1e-12) {
                continue;
            }
            const Point q = ClosestPointOnSegment(p, e.a, e.b);
            const double d2 = Norm2(q - p);
            if (d2 < best_d2) {
                best_d2 = d2;
                best_q = q;
            }
        }
        return best_q - p;
    }
};

struct SpatialGrid {
    int nx = 0;
    int ny = 0;
    BBox bounds;
    double cell_w = 1.0;
    double cell_h = 1.0;
    vector<vector<int>> bins;

    void init(const BBox& box, int desired)
    {
        bounds = box;
        const double rx = std::max(1.0, bounds.maxx - bounds.minx);
        const double ry = std::max(1.0, bounds.maxy - bounds.miny);
        const int base = std::max(8, std::min(256, desired));
        const double ratio = std::sqrt(rx / ry);
        nx = std::max(8, std::min(256, static_cast<int>(std::round(base * ratio))));
        ny = std::max(8, std::min(256, static_cast<int>(std::round(base / ratio))));
        if (nx <= 0) {
            nx = 8;
        }
        if (ny <= 0) {
            ny = 8;
        }
        cell_w = rx / nx;
        cell_h = ry / ny;
        if (cell_w <= 0.0) {
            cell_w = 1.0;
        }
        if (cell_h <= 0.0) {
            cell_h = 1.0;
        }
        bins.assign(nx * ny, {});
    }

    int ix(double x) const
    {
        int v = static_cast<int>(std::floor((x - bounds.minx) / cell_w));
        if (v < 0) {
            v = 0;
        }
        if (v >= nx) {
            v = nx - 1;
        }
        return v;
    }

    int iy(double y) const
    {
        int v = static_cast<int>(std::floor((y - bounds.miny) / cell_h));
        if (v < 0) {
            v = 0;
        }
        if (v >= ny) {
            v = ny - 1;
        }
        return v;
    }

    int id(int x, int y) const { return y * nx + x; }

    void addBox(const BBox& box, int idx)
    {
        if (!box.valid()) {
            return;
        }
        const double pad = 1e-10;
        const int x0 = ix(box.minx - pad);
        const int x1 = ix(box.maxx + pad);
        const int y0 = iy(box.miny - pad);
        const int y1 = iy(box.maxy + pad);
        for (int y = y0; y <= y1; ++y) {
            for (int x = x0; x <= x1; ++x) {
                bins[id(x, y)].push_back(idx);
            }
        }
    }

    const vector<int>& pointBin(const Point& p) const { return bins[id(ix(p.x), iy(p.y))]; }

    template <class F>
    void forEachOverlappingBox(const BBox& box, F&& func) const
    {
        const int x0 = ix(box.minx);
        const int x1 = ix(box.maxx);
        const int y0 = iy(box.miny);
        const int y1 = iy(box.maxy);
        for (int y = y0; y <= y1; ++y) {
            for (int x = x0; x <= x1; ++x) {
                func(bins[id(x, y)]);
            }
        }
    }
};

struct ConvexCell {
    vector<Point> poly;
    BBox box;
};

struct RawEdge {
    Point a;
    Point b;
    Point outward;
    int cell_id = -1;
    BBox box;
    vector<double> cuts;
};

struct BoundarySegment {
    Point a;
    Point b;
    BBox box;
};

static Point Normalize(const Point& v)
{
    const double len = Length(v);
    if (len <= EPS) {
        return {0.0, 0.0};
    }
    return v / len;
}

static void AddCut(vector<double>& cuts, double t)
{
    if (t <= EPS || t >= 1.0 - EPS) {
        return;
    }
    cuts.push_back(std::max(0.0, std::min(1.0, t)));
}

static void RegisterEdgeIntersection(RawEdge& e1, RawEdge& e2)
{
    const Point p = e1.a;
    const Point r = e1.b - e1.a;
    const Point q = e2.a;
    const Point s = e2.b - e2.a;
    const double rxs = Cross(r, s);
    const double q_pxr = Cross(q - p, r);

    if (std::fabs(rxs) <= EPS) {
        if (std::fabs(q_pxr) > EPS) {
            return;
        }
        const double rr = Norm2(r);
        const double ss = Norm2(s);
        if (rr <= EPS || ss <= EPS) {
            return;
        }

        auto param1 = [&](const Point& pt) {
            if (std::fabs(r.x) >= std::fabs(r.y)) {
                return (pt.x - p.x) / (std::fabs(r.x) <= EPS ? 1.0 : r.x);
            }
            return (pt.y - p.y) / (std::fabs(r.y) <= EPS ? 1.0 : r.y);
        };
        auto param2 = [&](const Point& pt) {
            if (std::fabs(s.x) >= std::fabs(s.y)) {
                return (pt.x - q.x) / (std::fabs(s.x) <= EPS ? 1.0 : s.x);
            }
            return (pt.y - q.y) / (std::fabs(s.y) <= EPS ? 1.0 : s.y);
        };

        double t0 = param1(e2.a);
        double t1 = param1(e2.b);
        const double lo = std::max(0.0, std::min(t0, t1));
        const double hi = std::min(1.0, std::max(t0, t1));
        if (hi < lo - EPS) {
            return;
        }

        AddCut(e1.cuts, lo);
        AddCut(e1.cuts, hi);
        const Point plo = e1.a + r * lo;
        const Point phi = e1.a + r * hi;
        AddCut(e2.cuts, param2(plo));
        AddCut(e2.cuts, param2(phi));
        return;
    }

    const double t = Cross(q - p, s) / rxs;
    const double u = Cross(q - p, r) / rxs;
    if (t < -EPS || t > 1.0 + EPS || u < -EPS || u > 1.0 + EPS) {
        return;
    }
    AddCut(e1.cuts, t);
    AddCut(e2.cuts, u);
}

static vector<double> SortedUniqueCuts(vector<double> cuts)
{
    cuts.push_back(0.0);
    cuts.push_back(1.0);
    std::sort(cuts.begin(), cuts.end());
    vector<double> out;
    out.reserve(cuts.size());
    for (double t : cuts) {
        if (out.empty() || std::fabs(t - out.back()) > 1e-10) {
            out.push_back(t);
        }
    }
    if (out.front() > 0.0) {
        out.insert(out.begin(), 0.0);
    }
    if (out.back() < 1.0) {
        out.push_back(1.0);
    }
    return out;
}

struct NfpSolver {
    enum class Mode {
        CONVEX_ONLY,
        GENERAL_UNION
    };

    Mode mode = Mode::CONVEX_ONLY;
    vector<Point> polyA;
    vector<Point> polyB;

    ConvexPrepared convex_nfp;

    vector<ConvexCell> cells;
    SpatialGrid cell_grid;
    vector<RawEdge> raw_edges;
    vector<BoundarySegment> boundary_segments;
    double scene_diag = 1.0;
    double outside_sample = 1e-7;

    void init(vector<Point> A, vector<Point> B)
    {
        polyA = std::move(A);
        polyB = std::move(B);
        EnsureCCW(polyA);
        EnsureCCW(polyB);

        if (IsConvexPolygon(polyA) && IsConvexPolygon(polyB)) {
            mode = Mode::CONVEX_ONLY;
            convex_nfp.build(ConvexNfpCell(polyA, polyB));
            return;
        }

        mode = Mode::GENERAL_UNION;
        buildGeneralUnion();
    }

    Point solveQuery(const Point& t) const
    {
        if (mode == Mode::CONVEX_ONLY) {
            return solveConvexQuery(t);
        }
        return solveGeneralQuery(t);
    }

    Point solveConvexQuery(const Point& t) const
    {
        if (convex_nfp.pointState(t) != 2) {
            return {0.0, 0.0};
        }
        return convex_nfp.nearestBoundaryVector(t);
    }

    bool pointInUnionInterior(const Point& p) const
    {
        if (cells.empty()) {
            return false;
        }
        const vector<int>& cand = cell_grid.pointBin(p);
        for (int id : cand) {
            const ConvexCell& cell = cells[id];
            if (!BoxContainsPoint(cell.box, p)) {
                continue;
            }
            if (PointInConvexStateLinear(cell.poly, p) == 2) {
                return true;
            }
        }
        return false;
    }

    bool pointInUnionClosed(const Point& p) const
    {
        if (cells.empty()) {
            return false;
        }
        const vector<int>& cand = cell_grid.pointBin(p);
        for (int id : cand) {
            const ConvexCell& cell = cells[id];
            if (!BoxContainsPoint(cell.box, p)) {
                continue;
            }
            if (PointInConvexStateLinear(cell.poly, p) != 0) {
                return true;
            }
        }
        return false;
    }

    Point solveGeneralQuery(const Point& t) const
    {
        if (!pointInUnionInterior(t)) {
            return {0.0, 0.0};
        }

        double best_d2 = std::numeric_limits<double>::infinity();
        Point best_q;
        for (const BoundarySegment& seg : boundary_segments) {
            if (Distance2ToBox(t, seg.box) > best_d2 + 1e-12) {
                continue;
            }
            const Point q = ClosestPointOnSegment(t, seg.a, seg.b);
            const double d2 = Norm2(q - t);
            if (d2 < best_d2) {
                best_d2 = d2;
                best_q = q;
            }
        }

        if (!std::isfinite(best_d2)) {
            for (const RawEdge& e : raw_edges) {
                const Point q = ClosestPointOnSegment(t, e.a, e.b);
                const Point probe = q + e.outward * outside_sample;
                if (pointInUnionClosed(probe)) {
                    continue;
                }
                const double d2 = Norm2(q - t);
                if (d2 < best_d2) {
                    best_d2 = d2;
                    best_q = q;
                }
            }
            if (!std::isfinite(best_d2)) {
                return {0.0, 0.0};
            }
        }

        return best_q - t;
    }

    void buildGeneralUnion()
    {
        vector<vector<Point>> partsA = DecomposeToConvexPieces(polyA);
        vector<vector<Point>> partsB = DecomposeToConvexPieces(polyB);

        BBox global_box;
        cells.clear();
        cells.reserve(partsA.size() * partsB.size());

        for (const auto& a : partsA) {
            for (const auto& b : partsB) {
                vector<Point> cell_poly = ConvexNfpCell(a, b);
                if (cell_poly.size() < 3) {
                    continue;
                }
                if (std::fabs(PolygonSignedArea(cell_poly)) <= EPS) {
                    continue;
                }
                EnsureCCW(cell_poly);
                ConvexCell cell;
                cell.poly = std::move(cell_poly);
                for (const Point& p : cell.poly) {
                    cell.box.expand(p);
                }
                global_box.expand(cell.box);
                cells.push_back(std::move(cell));
            }
        }

        if (cells.empty()) {
            scene_diag = 1.0;
            outside_sample = 1e-7;
            return;
        }

        const double dx = global_box.maxx - global_box.minx;
        const double dy = global_box.maxy - global_box.miny;
        scene_diag = std::max(1.0, std::hypot(dx, dy));
        outside_sample = std::max(1e-7, scene_diag * OUT_EPS_FACTOR);

        cell_grid.init(global_box, static_cast<int>(std::sqrt(static_cast<double>(cells.size()))) + 1);
        for (int i = 0; i < static_cast<int>(cells.size()); ++i) {
            cell_grid.addBox(cells[i].box, i);
        }

        buildBoundarySegments(global_box);
    }

    void buildBoundarySegments(const BBox& global_box)
    {
        raw_edges.clear();
        for (int cid = 0; cid < static_cast<int>(cells.size()); ++cid) {
            const auto& poly = cells[cid].poly;
            const int n = static_cast<int>(poly.size());
            for (int i = 0; i < n; ++i) {
                RawEdge e;
                e.a = poly[i];
                e.b = poly[(i + 1) % n];
                const Point dir = e.b - e.a;
                e.outward = Normalize({dir.y, -dir.x});
                e.cell_id = cid;
                e.box = MakeBox(e.a, e.b);
                raw_edges.push_back(std::move(e));
            }
        }

        if (raw_edges.empty()) {
            return;
        }

        SpatialGrid edge_grid;
        edge_grid.init(global_box, static_cast<int>(std::sqrt(static_cast<double>(raw_edges.size()))) + 1);
        for (int i = 0; i < static_cast<int>(raw_edges.size()); ++i) {
            edge_grid.addBox(raw_edges[i].box, i);
        }

        vector<int> seen(raw_edges.size(), -1);
        for (int i = 0; i < static_cast<int>(raw_edges.size()); ++i) {
            edge_grid.forEachOverlappingBox(raw_edges[i].box, [&](const vector<int>& bin) {
                for (int j : bin) {
                    if (j <= i) {
                        continue;
                    }
                    if (seen[j] == i) {
                        continue;
                    }
                    seen[j] = i;
                    if (raw_edges[i].cell_id == raw_edges[j].cell_id) {
                        continue;
                    }
                    if (!BoxIntersects(raw_edges[i].box, raw_edges[j].box)) {
                        continue;
                    }
                    RegisterEdgeIntersection(raw_edges[i], raw_edges[j]);
                }
            });
        }

        boundary_segments.clear();
        for (RawEdge& e : raw_edges) {
            vector<double> cuts = SortedUniqueCuts(std::move(e.cuts));
            const Point dir = e.b - e.a;
            for (int k = 0; k + 1 < static_cast<int>(cuts.size()); ++k) {
                const double t0 = cuts[k];
                const double t1 = cuts[k + 1];
                if (t1 - t0 <= 1e-12) {
                    continue;
                }
                const Point p0 = e.a + dir * t0;
                const Point p1 = e.a + dir * t1;
                const Point mid = (p0 + p1) * 0.5;
                const Point probe = mid + e.outward * outside_sample;
                if (pointInUnionClosed(probe)) {
                    continue;
                }
                BoundarySegment seg;
                seg.a = p0;
                seg.b = p1;
                seg.box = MakeBox(p0, p1);
                boundary_segments.push_back(std::move(seg));
            }
        }
    }
};

static void AppendAnswer(string& out, Point ans)
{
    if (std::fabs(ans.x) < 5e-13) {
        ans.x = 0.0;
    }
    if (std::fabs(ans.y) < 5e-13) {
        ans.y = 0.0;
    }
    char buf[64];
    const int len = std::snprintf(buf, sizeof(buf), "%.5f %.5f\n", ans.x, ans.y);
    out.append(buf, static_cast<size_t>(len));
}

} // namespace

int main()
{
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    int nA = 0, nB = 0;
    if (!(cin >> nA >> nB)) {
        return 0;
    }
    if (nA < 3 || nB < 3) {
        return 0;
    }

    vector<Point> A(nA), B(nB);
    for (int i = 0; i < nA; ++i) {
        cin >> A[i].x >> A[i].y;
    }
    for (int i = 0; i < nB; ++i) {
        cin >> B[i].x >> B[i].y;
    }

    string token;
    if (!(cin >> token)) {
        return 0;
    }

    NfpSolver solver;
    bool interactive = false;
    int K = 0;

    if (token == "OK") {
        interactive = true;
        solver.init(std::move(A), std::move(B));
        cout << "OK\n";
        cout.flush();
        if (!(cin >> K)) {
            return 0;
        }
    } else {
        solver.init(std::move(A), std::move(B));
        K = std::stoi(token);
    }

    vector<Point> queries(K);
    for (int i = 0; i < K; ++i) {
        cin >> queries[i].x >> queries[i].y;
    }

    if (interactive) {
        if (!(cin >> token) || token != "OK") {
            return 0;
        }
    }

    cout << K << endl;
    string out;
    out.reserve(static_cast<size_t>(K) * 28 + 8);
    for (int i = 0; i < K; ++i) {
        AppendAnswer(out, solver.solveQuery(queries[i]));
        if ((i + 1) % FLUSH_CHUNK == 0) {
            cout << out;
            cout.flush();
            out.clear();
        }
    }
    out += "OK\n";
    cout << out;
    cout.flush();
    return 0;
}
