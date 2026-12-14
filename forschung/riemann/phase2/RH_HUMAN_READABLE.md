# Menschlich lesbare Erklärung des Mechanismus (Phase II)

Unser Ansatz übersetzt die Frage nach Nullstellen der Riemannschen Zeta-Funktion außerhalb der kritischen Geraden $\operatorname{Re}(s) = \frac{1}{2}$ in zwei komplementäre Sprachen, die beide **keine** großen externen Theorien wie Shimura-Varietäten oder automorphe Theta-Lifts voraussetzen:

1. **Die analytische Seite (Volterra-Matching & Off-Axis-Energie):**  
   Eine Nullstelle $\rho = \frac{1}{2} + \delta + i\gamma$ entspricht dem exakten Zusammenpassen zweier aus $-\infty$ und $+\infty$ aufgebauter Volterra-Zustände $u_-^\alpha(0) = u_+^\alpha(0)$. In logarithmischen Koordinaten erzeugt ein Off-Axis-Quadrupol ($\delta \neq 0$) eine mit $e^{2\delta u}$ exponentiell wachsende Energie, während Moden auf der kritischen Geraden ($\delta = 0$) nur linear wie $8U$ wachsen.

2. **Die arithmetische Seite (Carmens Primzahlphasentorus & gerichtete Möbius-Korrelation):**  
   Schreibt man die bilineare Möbius-Summe $B(X)$ im logarithmischen Koordinatensystem und nutzt Fourier-Inversion, tritt der kritische Vorfaktor $\frac{1}{\sqrt{X}}$ exakt vor das Integral über $\widehat{k}(t)e^{-it\log X} M_H(t)^2$.  
   Dabei zeigt sich ein entscheidender struktureller Unterschied:
   - $M_H(t)M_H(-t) = |M_H(t)|^2$ misst **Quotientenfrequenzen** $\log(a/b)$ und hat auf dem Primzahlphasentorus das Haar-Mittel $\sum_{n \le H} \frac{\mu(n)^2}{n} \sim \frac{6}{\pi^2}\log H$.
   - $M_H(t)^2$ misst **Produktfrequenzen** $\log(ab)$ und hat auf dem vollen Torus das Haar-Mittel $1$ (unabhängig von $H$!).

   Warum ist RH damit noch nicht bewiesen? Weil die 1D-Bahn $t \mapsto (e^{it\log p})_{p \le H}$ im hochdimensionalen Torus $\mathbb{T}^{\pi(H)}$ verläuft und nahe Frequenzen $\log(n+1)-\log n \sim 1/n$ entlang dieser 1D-Bahn korrelieren können. Genau diese 1D-Bahn-Kontrolle ist der verbleibende Kern der Riemannschen Vermutung.
