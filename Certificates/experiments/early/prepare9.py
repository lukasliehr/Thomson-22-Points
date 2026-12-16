from pathlib import Path
import subprocess as sp
target='lib22_9_stable'
cpp=Path('lib22_6_stable.cpp').read_text()
cpp=cpp.replace('K=6, N=22','K=9, N=22').replace('0,9,12,16,19,21,25}', '0,14,24,32,39,45,50,54,57,60}').replace('x[6]*a[5];','x[6]*a[5]+x[7]*a[6]+x[8]*a[7]+x[9]*a[8];')
cpp=cpp.replace('.55,.44,.329,.207,.098,.049}', '.573,.477,.382,.289,.203,.127,.062,.015,.001}').replace('.062,.035,.038,.025,.009,.006}', '.04,.025,.018,.012,.008,.006,.003,.001,.001}')
cpp=cpp.replace('grid=40','grid=48')
Path(target+'.cpp').write_text(cpp)
sp.run(['g++','-DSUBDIVIDE','-O3','-march=native','-funroll-loops','-std=c++20','-fPIC','-shared',target+'.cpp','-o',target+'.so'],check=True)
