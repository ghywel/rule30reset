"""Draw the four exact Rule 30 histories in the six-tick corner example."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.patches import Rectangle
import numpy as np


def history(a,b,L):
    positions = np.arange(-2*L-4,3*L+5)
    row = np.ones(len(positions),dtype=np.uint8)
    row[positions==L-1] = a
    row[positions==L] = b
    window = (positions>=-2) & (positions<=L+1)
    observed = []
    for _ in range(L+1):
        observed.append(row[window].copy())
        row = np.roll(row,1) ^ (row | np.roll(row,-1))
    return np.stack(observed)


def outline(ax,x,t,width,height,color,weight):
    ax.add_patch(Rectangle((x-.5,t-.5),width,height,fill=False,
                           edgecolor=color,linewidth=weight))


def main():
    L = 6
    fig,axes = plt.subplots(2,2,figsize=(8.8,7.6))
    style = ListedColormap(["#f7f6f2","#262a30"])
    obs,inputs,gates = "#694a9f","#d08400","#008778"
    for ax,(a,b) in zip(axes.flat,[(0,0),(0,1),(1,0),(1,1)]):
        data = history(a,b,L)
        ax.imshow(data,cmap=style,vmin=0,vmax=1,interpolation="nearest",
                  extent=(-2.5,L+1.5,L+.5,-.5))
        ax.set_xticks(np.arange(-2,L+2))
        ax.set_yticks(np.arange(L+1))
        ax.set_xticks(np.arange(-2.5,L+2),minor=True)
        ax.set_yticks(np.arange(-.5,L+1),minor=True)
        ax.grid(which="minor",color="#bbbfc3",linewidth=.35)
        ax.tick_params(which="both",length=0,labelsize=8)
        for spine in ax.spines.values():
            spine.set_visible(False)
        outline(ax,-1,0,2,L+1,obs,1.8)
        outline(ax,L-1,0,2,1,inputs,2.4)
        for s in range(1,L):
            outline(ax,L-1-s,s,1,1,gates,1.6)
        outline(ax,0,L,1,1,obs,3.3)
        assert data[-1,2] == int(not(a or b))
        answer = "black" if data[-1,2] else "white"
        ax.set_title(f"Seed pair {a}{b}     ·     Final centre {answer}",loc="left",
                     fontsize=11,fontweight="bold",pad=8)
    for ax in axes[:,0]:
        ax.set_ylabel("Tick",fontsize=9)
    for ax in axes[1,:]:
        ax.set_xlabel("Site",fontsize=9)
    fig.suptitle("Four eastern starts, two observed outcomes",x=.08,ha="left",
                 y=.975,fontsize=19,fontweight="bold")
    fig.text(.08,.924,"Rule 30 on a black background, varying just the seed cells at sites 5 and 6.",
             ha="left",fontsize=11)
    handles = [Rectangle((0,0),1,1,fill=False,edgecolor=c,linewidth=2)
               for c in (inputs,gates,obs)]
    fig.legend(handles,["Variable seed pair","Open diagonal gates","Observed columns"],
               loc="lower center",ncol=3,frameon=False,bbox_to_anchor=(.5,.012),fontsize=10)
    fig.subplots_adjust(top=.855,bottom=.12,left=.08,right=.97,wspace=.25,hspace=.34)
    fig.savefig(Path(__file__).with_name("corner.png"),dpi=165,facecolor="white")
    plt.close(fig)


if __name__=="__main__":
    main()
