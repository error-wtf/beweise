# V36 · Was bleibt bei anderer Masse vom kritischen Zweig?

Carmen Casu und Lino Casu · SSZ M1. KI-gestützte Rechnung und Formalisierung. [V32](../ssz-v32/README.md) legt die Kopplung fest, [V33](../ssz-v33/README.md) den radialen Fluss. [V34](../ssz-v34/README.md) und [V35](../ssz-v35/README.md) untersuchen Licht und massive Testkörper auf dem kritischen Zweig.

Mit μ=GM/c²>0 und einer universellen Länge ℓ ist L=ℓ/μ. Der kritische Wert L★≈2,712474425 wählt M★=ℓc²/(G L★). Eine objektweise Wahl von ℓ wäre eine zusätzliche Anpassung. L=0 dient als Grenzmodell.

## Vom radialen Fluss zum Anfangswertproblem

Setze w=μ/ρ, p=−dy/dw, A=L² exp(2y) w⁴. Dann ist ρ²dy/dρ=μp und der Fluss aus V33 gleich μP. Division der radialen Gleichung durch −μ²/ρ² ergibt

    P = p + 2A p³,    y′ = −p,    P′ = −A p⁴ = −p(P−p)/2.
    y(0)=0, P(0)=1,    q=wp,    b=L exp(y) w²p.

Hier bedeutet Strich d/dw. Die kubische Abbildung ist surjektiv und hat Ableitung 1+6Ap²≥1. Ihr glatter inverser Zweig liefert ein lokal eindeutig lösbares System. Solange P positiv ist, gilt 0<p≤P und P fällt schwach. Aus 4p(P−p)≤P² folgt (1/P)′≤1/8. Integration liefert

    1/(1+w/8) ≤ P ≤ 1,    0 < p ≤ 1,    −w ≤ y ≤ 0.

Ein erster endlicher Nullpunkt von P widerspräche der unteren Schranke durch Stetigkeit. Auf jedem endlichen Intervall bleiben y und P in einem kompakten Bereich des glatten Vektorfelds. Der Fortsetzungssatz schließt deshalb einen endlichen maximalen Endpunkt aus. Das Zentrum ρ=0 entspricht w=∞ und ist damit nicht eingeschlossen.

## Bahnen und Grenzrechnung

Schreibe F=(1+b²(3q−2))/(1+6b²). Gesucht sind der erste aufsteigende Durchgang q=1/2 und der erste absteigende Durchgang S=2(1−q)(1−2q)−F=0 mit 0<q<1/2. Dann gelten am jeweiligen Ereignis R/μ=exp(−y)/w, am Ring zusätzlich impact/μ=exp(−2y)/w und Λ/Ω=√F bei F>0. Eine marginale Bahn wird erst mit dem Stabilitäts- und Eindeutigkeitsargument zur ISCO. Die Ereignissuche kann tangentiale Kontakte übersehen.

Bei L=0 gilt P=p=1, y=−w. Damit ist F=1, der Ring liegt bei w=1/2 und die erste Stabilitätsgrenze bei w=(3−√5)/4. Auf festen kompakten w-Intervallen erlaubt glatte Parameterabhängigkeit bei ε=L²=0 die Entwicklung P=1+εr+O(ε²), y=−w+εY+O(ε²). Für f(t)=exp(−2t)t⁴ folgt r′=−f und Y′=2f−r mit verschwindenden Anfangswerten. Also

    Y(w)=∫₀ʷ (w−t+2) f(t) dt.

Am ungestörten Ring ist die Ableitung von exp(2w)/w null und q′=1. Daher trägt die Verschiebung des Ringorts erst in zweiter Ordnung bei. Der relative lineare Koeffizient des Stoßparameters ist −2Y(1/2)≈−0,01149623254.

## Prüfumfang

[Lean](V36Mass.lean) prüft die statische Ableitung aus V32, Eindeutigkeit der kubischen Inversion, Flussidentität, Intervallschranken unter 0<p≤P und den Differentialgleichungen, Einsetzen der Grenzlösung sowie die erste Variation der kubischen Gleichung bei vorausgesetzter Differenzierbarkeit. [Kernelprotokoll](kernel.jsonl). Existenz, Fortsetzung, glatte Parameterabhängigkeit und Restglied sind hier analytisch argumentiert. Sie sind keine vollständigen Lean-Sätze.

Mit Python, NumPy und SciPy im Ordner ausführen.

    sha256sum -c INPUTS.sha256
    python3 -B ssz_v36_mass_family.py
    python3 -B check.py

Das unveränderte [Original](ssz_v36_mass_family.py) vergleicht RK45 und DOP853 auf 0≤w≤1,5. [Tabelle](mass.csv). „not found“ bezeichnet die endliche Suche. [Gegenprobe](check.py) vergleicht den exakten Grenzfall, das unabhängige V35-Shooting und den Störungskoeffizienten. Keine Intervallzertifizierung. Reguläre Quellen, die Realisierung des Plateaus, T09, träge Masse, rotierende Felder und die vollständige PPN- und Tensordynamik bleiben offen.
