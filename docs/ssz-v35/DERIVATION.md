# V34 und V35 — interne Gegenprüfung der Kreisbahnen

## Annahmen und Monotonie

V34 §1 und V35 §1 setzen einen globalen glatten kritischen Zweig mit ρ>0, ℓ>0, D=exp(y)>0, q=ρy′ zwischen 0 und 2/3 und den Grenzwerten 0 und 2/3 für u=−ln(ρ/ρ₀) gegen −∞ und +∞ voraus. Mit t=b², b=ℓDq/ρ, gilt in der **Notation von V35**

    F=(1+t(3q−2))/(1+6t),   q̇=qF,   ṫ=2t(1−q+F).

An jeder hypothetischen Nullstelle von q̇ gilt F=0, ṫ>0 und q̈=q F_t ṫ<0, denn F_t=(3q−8)/(1+6t)². Daher könnte q̇ nur von positiv nach negativ wechseln. Jeder negative Wert von q̇ würde somit dauerndes Fallen erzwingen, im Widerspruch zum höheren inneren Grenzwert. Folglich ist q̇>0. Die Existenz des globalen Zweigs und seine Randwerte bleiben Voraussetzungen.

## Geodäten und Stabilität

V34 §§2–7 verwenden die statische isotrope M1-Metrik mit Zeitkoeffizient −D² und räumlichem Faktor D⁻², zunächst c=1. Für C=D⁴/ρ² gilt ρC′/C=4q−2. Somit existiert genau eine kreisförmige Nullbahn bei q=1/2. Dort ist C″/C=−4q̇/ρ²<0. Aus der radialen Geodätengleichung und dt_coord/dλ=E/D² folgt für die positive Wachstumsrate in Koordinatenzeit Λ²=−D⁴C″/(2C). Mit Ω=D²/ρ ergibt sich Λ/Ω=√(2q̇)=√F am Ring. Der vorgegebene Wert b=0,572763146 liefert 0,53068695698. Das prüft die Umrechnung, keine unabhängige Integration. Die Nullbahn allein bestimmt keine beobachtete Helligkeitsverteilung.

Für massive Bahnen sei J=L² und V=D²+JC. Aus V′=0 folgt J=(ρ/D)²q/(1−2q), also q<1/2. Differenziert man die Kreisbahnbedingung entlang der Familie, erhält man V″ bei festem J gleich −C′J′. Da C′<0, entscheidet das Vorzeichen von J′. Es gilt ρJ′/J=S/(1−2q), H=2(1−q)(1−2q), S=H−F. Daher bedeutet S>0 radiale Stabilität.

## Schnitt und Tangentialfall

Für 0<q<1/2 ist 6H−3q+2>0. Auf S=0 gilt t=(1−H)/(6H−3q+2). Symbolisches Einsetzen in G=S_q qF+S_t·2t(1−q+F) ergibt wie in V35.2

    G|_{S=0}=A(q)P(q),   A=4(q−1)/(3q−8)>0,
    P=192q⁵−732q⁴+1008q³−640q²+190q−21.

Mit q=x/(2+2x) wird 4(1+x)⁵P zu x⁵+5x⁴+24x³+40x²−40x−84. Nach Division durch x>0 ist die Ableitung 4x³+15x²+48x+40+84/x² strikt positiv. Die Grenzwerte sind −∞ und +∞. Folglich gibt es genau eine einfache Nullstelle q_c≈0,281697942723 mit P′(q_c)>0.

Entscheidend für V35 §6 ist S_t=(8−3q)/(1+6t)²>0. Damit sind (q,S) lokal glatte Koordinaten. Schreibe G in diesen Koordinaten als g(q,S). Nur für S=0 gilt g(q,0)=A(q)P(q). Bei hypothetischem Kontakt (q_c,0) ist Ṡ=0, also

    S̈=g_q q̇+g_S Ṡ=A(q_c)P′(q_c)q̇>0.

Das wäre ein striktes lokales Minimum. Rechts davon wäre S positiv. Dort könnten jedoch alle weiteren Nullstellen nur aufwärts durchlaufen werden, obwohl S(1/2)=−F<0 gilt. Derselbe Widerspruch verbietet jeden aufsteigenden Schnitt oberhalb q_c. Unterhalb q_c sind alle Nullstellen strikt absteigend. Wegen S→1 im Fernfeld und S(1/2)<0 gibt es genau eine. Sie trennt den äußeren stabilen vom inneren instabilen Bereich. Für 1/2≤q<2/3 gilt ohnehin H≤0<F. Auch R=ρ/D ist streng wachsend in ρ, da d ln R/d ln ρ=1−q>0.

## Physikalische Reichweite

Der Beweis bestimmt die Zahl der Bahnen auf diesem Zweig. Die angegebenen Radien in Masseneinheiten benötigen zusätzlich die numerische Lösung und deren Fernfeldnormierung. V34 §8 setzt M_grav c²=E=e(Q) und ein endliches Supremum E★ voraus. Daraus folgt eine obere Schranke E★/c². Ob sie erreicht wird, welche Quellen sie erfasst und wie ℓ unabhängig festgelegt wird, bleibt offen.
