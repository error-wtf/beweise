# 4 · Fernfeld ohne vorgegebene Newton-Form

Die [Außenhypothesen](V31Flux.lean) nennen Positivität, Z≤1, nichtnegative Ableitung v, Z→1, die Flussdefinition, die klassische Euler-Gleichung und F→P. Sie enthalten keine Entwicklung in Potenzen von 1/r. Für ein Radialfeld mit klassischer Gleichung und stetiger nichtnegativer Ableitung liefert [classical_field](V31Field.lean) diese Außenhypothesen mit P gleich dem quartischen Flussintegral.

## Explizite Restabschätzung

Da ZF monoton gegen P wächst, gilt für r≥1

    0 ≤ r²v ≤ r²v/Z ≤ ZF ≤ P.
    0 ≤ P−ZF ≤ 8ℓ²P⁴/r⁵.

Die zweite Abschätzung entsteht aus (ZF)′=8ℓ²r²v⁴ und v≤P/r². Lean verwendet eine Vergleichsfunktion und verzichtet auf den zusätzlichen Faktor 1/5 der exakten Integration. Aus der Flussdefinition folgt weiter

    ZF−r²v/Z = 8ℓ²r²Zv³ ≤ 8ℓ²P³/r⁴.
    0 ≤ P/r²−v/Z ≤ 8ℓ²(P⁴+P³)/r⁶.

Da log Z+P/r im Unendlichen verschwindet, liefert erneuter Vergleich die explizite Schranke

    0 ≤ log Z(r)+P/r ≤ 8ℓ²(P⁴+P³)/r⁵.

Unter der Identifikation P=GE/2 folgt für y=2 log Z in [far_field_energy](V31Field.lean) die formale Big-O-Aussage

    y(r) = −GE/r + O(r⁻⁵).

Dies ist eine konditionale Aussage über das statische radiale Variationsmodell. E darf erst nach dem Nachweis der Energiegleichheit mit E⋆ identifiziert werden. Die Exponentialentwicklung für D=exp(y) folgt analytisch durch Taylorentwicklung bis zur vierten Ordnung. Die euklidische Radialkoordinate von M1 ist keine abgeleitete Raumzeitkoordinate. Eine kovariante Dynamik, eine PPN-Übereinstimmung oder eine empirische Bestätigung folgen aus diesem Resultat nicht.
