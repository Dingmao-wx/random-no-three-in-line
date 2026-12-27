"""Generate the two edge plots. Requires NumPy, SciPy and Matplotlib.
Truncate the sawtooth sum and the primitive-direction height at H.
"""
from pathlib import Path
import numpy as np
from scipy.special import polygamma
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator

A = 6 / np.pi**2
c = A**(-.5)


def edge_values(H, mesh):
    # Mesh indices and thresholds use integer arithmetic, including ties.
    j = np.arange(1, H+1, dtype=np.int64)
    pairs = (np.gcd(j[:, None], j[None, :]) == 1)
    pre = np.pad(np.cumsum(pairs, axis=1, dtype=np.int32), ((0, 0), (1, 0)))

    def g(z):
        return np.log1p(z)-z+.5*z*z

    def block(i, right):
        # Integrate R on [0,y/k] and take its directional derivative.
        if not i:
            return 0., 0.
        y = i/mesh
        x = y/j
        m = (mesh*j)//i
        B = .5*((m+1)*x*x + polygamma(1, m+1))-x
        side = (mesh*j-int(right))//i
        return y*np.log(y)+B.sum(), np.log(y)+1+(((side+1)*x-1)/j).sum()

    def rays(i, right):
        # upper number of partners with j/u <= y for each fixed u
        # and with u < j/y for each fixed j on the right side.
        if not i:
            return 0., 0.
        capped = pre[j-1, (i*j-int(not right))//mesh]
        linear = pre[j-1, np.minimum(H, (mesh*j-int(right))//i)]
        z = (c*i/mesh)/j
        value = capped @ g(c/j) + linear @ g(z)
        derivative = linear @ (c*z*z/((1+z)*j))
        assert capped.sum()+linear.sum() == pre[:, -1].sum()
        return value, derivative

    ref = block(mesh, False)[0]
    ref_g = rays(mesh, False)[0]
    data = []
    for i in range(mesh+1):
        y = i/mesh
        b, db = block(i, True)
        r, dr = block(mesh-i, False)
        s, ds = rays(i, True)
        t, dt = rays(mesh-i, False)
        value = np.exp(-c*c*(A*(b+r-ref)+y*(1-y))+s+t-ref_g)
        slope = -c*c*(A*(db-dr)+1-2*y)+ds-dt
        data.append((y, value, slope if 0 < i < mesh else np.nan))
    data = np.array(data)
    assert np.max(np.abs(data[:, 1]-data[::-1, 1])) < 1e-10
    jump = c*c*2/(2+c)
    assert abs(2*data[mesh//2, 2]-jump) < A*c*c/H+1e-10
    return data.T


def plot():
    y, h, slope = edge_values(1400, 1200)
    blue, rust, ink = "#125780", "#b04923", "#18303e"
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9,
                         "pdf.fonttype": 42, "axes.labelcolor": ink,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "axes.edgecolor": "#889da9", "axes.linewidth": .65})
    fig, ax = plt.subplots(1, 2, figsize=(7.25, 2.62))
    fig.subplots_adjust(bottom=.21, top=.83, left=.075, right=.975, wspace=.25)
    for a, title in zip(ax, ("Relative edge weight", "Right slope of log weight")):
        a.set_title(title, fontsize=10, color=ink, weight="bold", pad=10)
        a.set_xlim(0, 1)
        a.set_xticks([0, .25, .5, .75, 1], ["0", "¼", "½", "¾", "1"])
        a.tick_params(colors=ink, length=2.5, labelsize=8)
        a.set_xlabel("Position along the side", fontsize=8)
        a.grid(axis="y", color="#e0e8ed", linewidth=.55)
        a.set_axisbelow(True)
    ax[0].plot(y, h, lw=1.45, color=blue)
    ax[0].scatter([.5], [h[600]], s=15, color=rust, zorder=3)
    ax[1].plot(y, slope, linewidth=.9, color=blue)
    ax[1].set_ylim(-4.5, 4.5)
    ax[1].yaxis.set_major_locator(FixedLocator([-4, -2, 0, 2, 4]))
    ax[1].plot([.5, .5], [-slope[600], slope[600]], color=rust, marker="o",
               markersize=3, lw=1.5)
    fig.savefig(Path(__file__).with_name("profile.pdf"), metadata={"CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    plot()
