# V35 · Eindeutigkeit der marginal stabilen Kreisbahn

Forschungsansatz von Carmen Casu und Lino Casu. KI-gestützte Formalisierung. [V34](../ssz-v34/README.md) · [Analytische Gegenprüfung](DERIVATION.md) · [Prüfprotokoll](REVIEW.md).

## Ein Beweis ohne Annahme eines transversalen Schnitts

Verwende u nach innen zunehmend, t=b², q̇=qF und ṫ=2t(1−q+F), wobei F=(1+t(3q−2))/(1+6t). Im zeitartigen Bereich q<1/2 ist S=2(1−q)(1−2q)−F das Stabilitätskriterium. Für J=L² gilt d log J/d log ρ=S/(1−2q). Die Identifikation mit radialer Stabilität folgt aus der Potentialrechnung in der [Herleitung](DERIVATION.md).

[V35Polynomial](V35Polynomial.lean) löst S=0 nach t auf, bestimmt die Ableitung an der Grenze und beweist die eindeutige Nullstelle von P im Intervall (0,1/2). Dazu wird das transformierte Polynom durch x>0 geteilt und die strenge Monotonie direkt bewiesen.

[V35Stability](V35Stability.lean) geht über die Randidentität hinaus. Mit A(q)=4(1−q)/(8−3q) gilt auf dem gesamten Zweig

    Ṡ = A(q)P(q) + B(u)S,    B(u) = correction(q(u),S(u)).

Die explizite Funktion correction ist für q<2/3 stetig. Sie darf vom tatsächlichen Wert S abhängen. Entlang der gegebenen Lösung hat Y=S exp(−∫₀ᵘ B) die Ableitung exp(−∫₀ᵘ B) A(q)P(q). Der Faktor ist positiv. Y fällt bis zum Durchgang durch q_c≈0,28169794 und steigt danach bis zum Photonenring. Dort ist Y negativ. Damit ist schon am Minimum und im gesamten zweiten Abschnitt keine Nullstelle möglich. Im ersten Abschnitt gibt es wegen eines positiven äußeren Wertes genau eine. Auch eine tangentiale Berührung am Minimum ist ausgeschlossen.

**Geltungsbereich von unique_on_branch.** Lean prüft diese Eindeutigkeit vor dem Ring unter den expliziten Gleichungen, q∈(0,2/3), t≥0, F>0, einem Ringzeitpunkt, einem positiven äußeren S-Wert und beliebig kleinen q-Werten. V34 gibt separate hinreichende Bedingungen für F>0 und die Ringexistenz. S→1 folgt analytisch aus q,t→0. Die Konstruktion einer globalen Materielösung ist kein Teil des Satzes. [17 öffentliche Deklarationen](kernel.jsonl).

## Messgrößen im Modell

Am Ring folgt aus der linearisierten Nullgeodäte Λ²=−D⁴C″/(2C) in Einheiten c=1. Mit Ω=D²/ρ und q=1/2 gibt das (Λ/Ω)²=F. Lean prüft den algebraischen Quotienten. Die [Studie](orbits.txt) liefert Λ/Ω≈0,530687 und R_ISCO/μ≈5,895111. Die Vergleichswerte im Schwarzschild-Modell sind 1 und 6. Diese Modellzahlen sind keine Messdaten.

Die Normierung spielt in den letzten Stellen eine Rolle. Im Fernfeld ist y≈−q. Deshalb verwendet die Studie L≈exp(log b−2 log q+q) und verschiebt y auf y(∞)=0. Setzt man stattdessen den endlichen V33-Wert b/q² bei log b=−30 ein, ändern sich die Radien relativ um etwa 1,86·10⁻⁷. Für R_ph/μ ergibt sich 2,36788447 statt 2,36788491. Das erklärt die Größenordnung der Abweichung vom Entwurf. Die letzten Ziffern sind nicht intervallzertifiziert.

## Reichweite der Zahlenwerte

Die kritischen Bahnwerte gelten für L=ℓc²/(GM)≈2,712474425. Bei festem ℓ wählt das genau eine Massenskala aus. [V36](../ssz-v36/README.md) untersucht andere L. Ein formaler Vakuumorbit kann innerhalb einer Materiequelle liegen. Existenz und Radius einer passenden Quelle sind gesondert zu zeigen.
