"""Numerical, all sixty mesh edges required strong."""
import cases
cases.ACTIVE.clear()
from hinge import *
class Strong(Hinge):
    def simple(self):
        assert not self.O
        if os.getenv('LOCAL')=='1':
            from price import impose
            impose(self)
