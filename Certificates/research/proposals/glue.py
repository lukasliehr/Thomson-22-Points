from hinge import *
from skeleton import Skeleton
class Glue(Hinge,Skeleton):
    def simple(self):
        Hybrid.simple(self)
        self.addtensor()
    def second(self,e,w):
        k=[j for j,s in enumerate(e) if s]
        if len(k)==2 and sum(e)==2:
            x,y=[edge(*(w[r] for r in E6[j])) for j in k]
            if tuple(sorted((x,y))) and ((x in E0 and y in E0) or '1' in os.getenv('BLOCKS','0')):
                if set(x)&set(y):return
                t=self.two(x,y)
                a,b=dom0(x,0);d,f=dom0(y,0)
                c=(a+b)*.5;r=(b-a)*.5
                m=(d+f)*.5;s=(f-d)*.5
                return scale(many(t,scale(self.t(*x),-m),scale(self.t(*y),-c),unit(c=c*m)),1/(r*s))
