# Gegenkerne: genaue Grenze der analytischen Prämissen

## G1 – auch strikte Logkonkavität reicht nicht

Für x∈ℝ setze

    K_B(x)=cosh(1)exp(−x²/64) + [exp(−(x−4)²/64)+exp(−(x+4)²/64)]/2
          =exp(−x²/64)[cosh(1)+exp(−1/4)cosh(x/8)].

Der Kern ist gerade, strikt positiv, analytisch und besitzt alle exponentiell gewichteten Momente. Für B(x)=cosh(1)+exp(−1/4)cosh(x/8) ist (log B)″ die Varianz der drei Steigungen 0, ±1/8 unter den normierten Gewichten der drei positiven Exponentialterme. Damit ist (log B)″≤1/64 und (log K_B)″≤−1/64. Insbesondere bleibt die strikte Logkonkavität nach jeder reellen Exponentialkippung erhalten. Bei beliebigem reellen Tilt ist die gesamte Hankel-Hierarchie strikt positiv definit: das Quadrat jedes nichtnullen Polynoms hat positives Integral gegen die überall positive Dichte. Diese Tatsache gilt auch für die verschobene Xi-Quelle unten, dort aber ohne Logkonkavitätsclaim.

Die gaußsche Fourier-Formel und Verschiebung liefern

    D_B(α) = 8√π exp(−16α²)[cosh(1)+cos(4α)].

Zunächst reell; lokale exponentielle Dominanz liefert die gesamte Fortsetzung. Daher liegt bei α*=(π+i)/4 eine Nullstelle, und sämtliche Nullstellen des Faktors haben Im α=±1/4: cosh(4z)+cosh(1)=2 cosh(2z+1/2)cosh(2z−1/2) für z=iα. Der Nenner einer relativen Normalisierung an |Im α|>1/2 ist überall nullstellenfrei, aber die Normierung beseitigt α* nicht. Grenze: D_B ist von Ordnung 2, nicht Ordnung 1. Keine Aussage über Totalpositivität aller benötigten Ordnungen.

## X1 – gestörte Xi-Quelle mit derselben Ordnung und intakter Euler-Halbebene

Sei K der tatsächlich formalisierte gerade Xi-Kern. Die reelle Positivität folgt aus `RiemannXiKernel.xi_kernel_positive` zusammen mit der reellwertigen Theta-Reihe (dokumentiert in `Envelope.lean`). Setze C=cosh(1)+cosh(2)>0 und

    K_*(x)=[cosh(1)K(x)+(K(x−4)+K(x+4))/2]/C.

Für alle komplexen α ergibt reine Translation der absolut konvergenten Integrale

    D_*(α)=[cosh(1)+cos(4α)]D(α)/C.

Die Identität ist ohne zusätzliche Annahmen an die Nullstellen von D bewiesen. Diese Störung erhält Positivität und Geradheit, die schnelle beidseitige Abnahme des Xi-Kerns, alle exponentiellen Momente, die ξ-Spiegelsymmetrie und die Werte J_*(0)=J(0), J_*(1)=J(1). Als Produkt einer ganzen Funktion von Ordnung 1 mit einer Funktion von Exponentialtyp ist J_* von Ordnung höchstens 1 (und wegen des erhaltenen Wachstums auf der positiven reellen Achse von genau 1). Ohne RH folgt aus `JumpLog.expanded` und Spiegelung Nichtverschwindung für Re s>1 und Re s<0 – die beiden neuen Nullstellenlinien Re s=1/4,3/4 liegen vollständig innerhalb des kritischen Streifens. Insbesondere fällt J_* bei fester vertikaler Geraden gegen null: der Multiplikator ist dort sogar beschränkt.

Der Tilt-Faktor als Funktion von z=s−1/2 lautet M(z)=cosh(1)+cosh(4z). Für Re z>1/4 gilt auf dem gesamten Gebiet

    M′/M(z)=2[tanh(2z+1/2)+tanh(2z−1/2)],
    Re tanh(x+iy)=sinh(2x)/[cosh(2x)+cos(2y)]>0 für x>0.

Somit erhält J_* auch die strikte Positivität von Re(J′/J) im Euler-Gebiet Re s>1 (Lagarias (1.4) für J, plus positiver Beitrag des Faktors). Aber D_*(α*)=0 unabhängig vom Wert von D(α*), ganz ohne Division. Die vorhandenen Residuen oder Vorzeichen beim Xi-Kern ändern sich durch den Störfaktor; die neue Nullstelle ist keine Aussage über ξ selbst. Das arithmetisch exakte `JumpLog.expanded` wird ausdrücklich nicht erhalten: M′/M hat einen zusätzlichen nichtverschwindenden Summanden schon im sicheren Gebiet Re s>1. **Genau dieser Unterschied ist eine sinnvolle Negativkontrolle für künftige Brücken.** Strikte Logkonkavität von K_* wird nicht behauptet, und G1 und X1 dürfen nicht zu einem einzigen Gegenbeispiel mit sämtlichen Prämissen zusammengesetzt werden.

## Nachweisgrenze

Diese beiden Varianten sind analytisch hergeleitete Gegenmodelle, kein Neuheitsanspruch und keine formale Verifikation dieser beiden Integralidentitäten. `EXPERIMENTS/controls.py` prüft ausgewählte exakte Identitäten und unabhängige numerische Zeugen. Ursprüngliches Gegenmodell: gleiches D-Faktormuster mit schmalerem Gauß e^(−x²); siehe Arbeitsauftrag. Referenz zur Positivität außerhalb des kritischen Streifens: Lagarias, Acta Arith. 89 (1999), (1.4), Satz 1.1, https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8932.pdf.
