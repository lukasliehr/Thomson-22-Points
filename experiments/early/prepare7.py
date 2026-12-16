from pathlib import Path
import subprocess as sp
target='lib22_7_stable'
cpp=Path('lib22_6_stable.cpp').read_text()
cpp=cpp.replace('K=6, N=22','K=7, N=22').replace('0,9,12,16,19,21,25}', '0,12,17,22,25,28,32,36}').replace('x[6]*a[5];','x[6]*a[5]+x[7]*a[6];')
cpp=cpp.replace('.55,.44,.329,.207,.098,.049}', '.57,.47,.365,.267,.160,.073,.028}').replace('.025,.009,.006}', '.025,.009,.006,.003}')
Path(target+'.cpp').write_text(cpp)
sp.run(['g++','-DSUBDIVIDE','-O3','-march=native','-funroll-loops','-std=c++20','-fPIC','-shared',target+'.cpp','-o',target+'.so'],check=True)
