#include <flint/arb.h>
#include <stdio.h>
// Fixed alpha=2, b=3: independent high-precision check of the first correction.
int main(void){arb_t t,x,y,e,z,c,err,lim;arb_init(t);arb_init(x);arb_init(y);arb_init(e);arb_init(z);arb_init(c);arb_init(err);arb_init(lim);const slong prec=256;arb_set_ui(z,13);arb_sqrt(z,z,prec);arb_set_si(c,-6);arb_div(c,c,z,prec);
for(int j=4;j<=10;j+=3){arb_one(t);arb_mul_2exp_si(t,t,-j);arb_mul_ui(x,t,2,prec);arb_mul_ui(y,t,3,prec);arb_cos(x,x,prec);arb_cos(y,y,prec);arb_mul(e,x,y,prec);arb_acos(e,e,prec);arb_div(e,e,t,prec);arb_sub(err,e,z,prec);arb_div(err,err,t,prec);arb_div(err,err,t,prec);arb_sub(err,err,c,prec);arb_abs(err,err);arb_mul(lim,t,t,prec);arb_mul_ui(lim,lim,8,prec);if(!arb_lt(err,lim))return 1;printf("t=2^-%d scaled coefficient error ",j);arb_printn(err,18,0);puts("");}puts("PASS certified intervals, sampled steps only");return 0;}
