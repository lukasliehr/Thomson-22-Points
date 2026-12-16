set -eu
cd "$(dirname "$0")"
# Signal a restricted z interval by a sentinel outside the range of B[2].
sed -e 's/B\[i\]=\*q++;/B[i]=*q++;if(i==2\&\&fabs(B[i])>1.)B[i]=0;/' -e 's/m.a\[i\]\[i\]=4.;/if(i==2 \&\& x[h+2]>1) u[i]=acos(fabs(x[h+2])-2);if(i==2 \&\& x[h+2]<-1) l[i]=acos(fabs(x[h+2])-2);m.a[i][i]=4.;/' ../degrees/min.cpp > restricted.cpp
g++ -O3 -march=native -ffast-math -fPIC -shared -std=c++20 restricted.cpp -o min.so
