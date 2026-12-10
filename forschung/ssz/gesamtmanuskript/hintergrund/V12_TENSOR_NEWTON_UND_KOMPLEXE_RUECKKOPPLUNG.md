# SSZ V12 – Tensorraum, Newton-Grenze und komplexe Rückkopplung

9. Dezember 2026. **Analytischer Arbeitsstand; keine Kernel-Verifikation.**
Grundlage: unverändertes V11-Zielregister und die mitgelieferte Tiefenanalyse
(`reference/V12_quellen/V12_Forschungsregister_Original.txt`). Alle neuen
Koeffizientenwirkungen sind Referenzmodelle, nicht aus Wellenphasensegmenten
fundamental abgeleitete Naturgesetze. Einheiten c=ħ=1, sofern nicht anders angegeben.

## 1. Exakte Steifigkeit, inverse Matrix und Uhrenrate (V12-001)

Setze u_j=√3 n_j (Vorzeichenprodukt +1), W=Σ b_j>0 und v=Σ b_j u_j.
Schreibe N=(n_1,...,n_4), D=diag(b_j), v_n=N b. Aus V11:

C=(3/4)(NDNᵀ-v_n v_nᵀ/W)=(1/4)(Σ b_j u_j u_jᵀ-vvᵀ/W).

Für jedes b_j>0 ist C strikt positiv, da die Richtungsdifferenzen R³ aufspannen
und die Paarvarianz gleich kᵀ C k ist. Die Schur-Komplement-Identität für
die erweiterte Matrix mit Spalten (1,n_j) liefert

det C=(3/4)³ det([1;N])² Π b_j/W=4 Π b_j/W,

weil det([1;N])²=256/27.

**Neues Resultat: C⁻¹=(3/4) Σ n_j n_jᵀ/b_j=(1/4)Σ u_j u_jᵀ/b_j.**
Beweis: N1=0, NNᵀ=(4/3)I, NᵀN=(4/3)I₄−(1/3)11ᵀ.
Multipliziere Q=NDNᵀ−v_n v_nᵀ/W mit ND⁻¹Nᵀ.
Der erste Term ergibt (16/9)I−(1/3)v_n 1ᵀD⁻¹Nᵀ; der zweite
kompensiert den Rang-eins-Term exakt. Also Q ND⁻¹Nᵀ=(16/9)I.
Der Faktor (3/4) in C liefert die behauptete Inverse.
Die drei Diagonalen von C⁻¹ sind daher auch **nichtlinear** gleich,
nicht nur in der Linearisierung bei gleichen Gewichten. Umgekehrt lässt
sich jede solche Matrix aus vier reziproken Gewichten rekonstruieren,
wenn die vier entsprechenden linearen Koeffizienten strikt positiv sind.
Für eine Matrix mit Diagonale t und Nebendiagonalen p=Cinv_xy,
q=Cinv_xz,r=Cinv_yz lauten diese Koeffizienten
t+p+q+r, t−p−q+r, t−p+q−r, t+p−q−r.

Für H=diag(−a,C) und absolut normierte metrische Dichte gilt
g=√(a det C) H⁻¹; A=(det C/a)^(1/4). Somit

1+Xi_out = [a W/(4 Π b_j)]^(1/4).

Positivität von a und b_j genügt für Lorentz-Signatur, nicht für Xi_out≥0.
Letzteres erfordert a≥det C. Keine geschwindigkeitsabhängige Variable in g.

## 2. Zwei Orientierungen genügen für den linearen Tensorraum (V12-002)

Ein Rahmen erzeugt im isotropen Ausgangszustand die vierdimensionale
lineare Menge span{I,E_xy,E_xz,E_yz}, wobei E_ij=e_i e_jᵀ+e_j e_iᵀ.
Die im Ausgangstext vorgeschlagenen 45°-Rotationen um z und x liefern
mit dem ersten Rahmen Rang 5 bzw. 6.

**Verbesserung:** Zwei passend gewählte Rahmen sind bereits hinreichend.
Wähle die rationale Rotation (Quaternion (1,2,3,4), normiert):

R=(1/30)[[-20,4,22],[20,-10,20],[10,28,4]].

RᵀR=I, det R=1. In der Koordinatenordnung (xx,yy,zz,xy,xz,yz) bilden
I,E_xy,E_xz,E_yz,R E_xy Rᵀ,R E_xz Rᵀ eine Basis mit Determinante −16/9.
Insbesondere sind die Diagonalen der beiden rotierten Scherungen
(−8,−20,28)/45 und (−44,40,4)/45. Für ein beliebiges symmetrisches
Ziel T mit Diagonale (x,y,z) setze t=(x+y+z)/3 und

u=−3/80 [40(x−t)+44(y−t)],
v=−3/80 [20(x−t)−8(y−t)].

Dann hat tI+u R E_xy Rᵀ+v R E_xz Rᵀ genau die gewünschte Diagonale.
Die drei Rest-Nebendiagonalen lassen sich mit E_xy,E_xz,E_yz frei ergänzen.
Die Gewichte eines Rahmens erhält man linear wie in Abschnitt 1,
hier als Störungen d_j um ein positives isotropes Gewicht.
Damit bleiben für hinreichend kleine Störungen alle Gewichte positiv.

Dies ist eine minimale Zahl **unabhängig gewichteter Rahmen** für volle
lineare Darstellbarkeit (ein Rahmen hat Rang vier). Bei einem gewählten
arithmetischen Parallelmodell C_eff=(C_1+R C_2 Rᵀ)/2 besitzt die Ableitung
vollen Rang sechs; der lokale Submersionssatz liefert eine offene
Umgebung des isotropen C_eff im SPD-Raum. Die Halbierung wird durch
Verdopplung der linearen Störgewichte kompensiert.

Wichtig: Das Parallelmodell ist eine zusätzliche effektive Kopplungsannahme,
kein Homogenisierungssatz für ein rotierendes einzelnes Diamantgitter.
Ein gemeinsamer Orientierungswechsel eines isotropen C allein erzeugt keine
lineare Tensorstörung. Die zwei Rahmen bedeuten keine nachgewiesenen acht
Nachbarn eines physikalischen Knotens. Sechs darstellbare Komponenten
sind nicht sechs propagierende gravitative Freiheitsgrade.

## 3. Langreichweitiger Newton-Kandidat und seine Normierung (V12-003)

V11 mit rein lokalem quadratischen Potential kann kein statisches
langreichweitiges Feld erzeugen. Ergänze einen räumlichen Gradiententerm
und wähle für den isotropen Referenzsektor

L_coeff = (K_q/2)[q_t²/v_q²−|∇q|²]
        + (K_s/2)[s_t²/v_s²−|∇s|²−μ_s² s²],

mit K_q,K_s,v_q,v_s>0, μ_s>0. Die q-Variable bleibt masselos.
Das ist eine gewählte bevorzugt-zeitliche skalare Wirkung, keine ART-Ableitung.
Für vorgegebene Quellen J_q,J_s gilt statisch

−K_q Δq=J_q, K_s(−Δ+μ_s²)s=J_s.

Die Greenschen Funktionen auf R³ (abklingende Randbedingung) sind
1/(4πr) und exp(−μ_s r)/(4πr). Damit existiert im q-Sektor ein 1/r-Feld
und im s-Sektor ein abgeschirmtes Feld. Die positive Koeffizientenenergie
folgt aus K_q,K_s>0. Auf einem periodischen endlichen Graphen kann ein
masseloses q mit nichtverschwindender Gesamtquelle nicht stationär sein:
Die Summe des Graph-Laplacians ist null. Für statische Simulationen
Dirichlet-Randwerte oder eine explizite physikalisch begründete Neutralisierung
verwenden, nicht stillschweigend den Nullmodus entfernen.

Mit dem komplexen Materiemodell aus Abschnitt 4 ergibt sich im schwachen
Feld J_q=K−V/2, J_s=−T−3V/2. Für langsam bewegte, verdünnte,
nahezu harmonische massive Materie gilt K≈V, T≪V und ρ≈K+V,
also J_q≈ρ/4 und J_s≈−3ρ/4 (ρ hier Ruheenergiedichte bei c=1).
Wähle K_q=1/(64πG). Dann folgt

Δq≈−16πGρ, q≈4U, U=G∫ρ(x')/|x−x'| dx'.

Für lokalisierte Quellen im Fernfeld ist s exponentiell abgeschirmt
(bei μ_s>0); damit A=1−U+o(U), B=1+2U+o(U) im linearen Fernfeld.
Diese Aussage gilt für fest vorgegebene bzw. perturbativ kontrollierte
nichtrelativistische Quellen. Druck, Bindung und relativistische Materie
ändern J_q. Bei masselosem s würde im Allgemeinen auch s ein 1/r-Feld
tragen, sodass γ=1 nicht automatisch folgt. μ_s ist ein neuer Parameter.
Die Wahl K_q ist Newton-Kalibrierung, keine mikroskopische Herleitung von G.
Sobald s abgeschirmt ist, fällt das lineare Fernfeld mit der früheren
exponentiellen Metrik zusammen; die Abweichung im zweiten optischen
Ordnungskoeffizienten bleibt ungeklärt, kein Schwarzschild-Beweis.

## 4. Komplexe logarithmische Materie und Quellen (V12-004)

Verwende P(u)=m_*²u+(λ/b)log(1+bu), m_*²=m²−λ>0, b,λ>0.
Mit a=e^q, b_space=e^s (nicht mit Potentialparameter b verwechseln)
und D=√(−g)=exp((q+3s)/2) wählen wir die metrische Materiewirkung

L_m=e^q |Ψ_t|²−e^s |∇Ψ|²−D P(|Ψ|²).

Euler–Lagrange:

∂t(e^q Ψ_t)−∇·(e^s∇Ψ)+D P'(|Ψ|²)Ψ=0,
(K_q/v_q²)q_tt−K_q Δq=e^q|Ψ_t|²−D P/2,
(K_s/v_s²)s_tt−K_s Δs+K_s μ_s²s=−e^s|∇Ψ|²−3D P/2.

Lokale U(1)-Kontinuität:
ρ_Q=−2 Im(Ψ̄ e^q Ψ_t), j_Q=2 Im(Ψ̄ e^s∇Ψ),
∂tρ_Q+∇·j_Q=0. Das Vorzeichen entspricht Ψ=e^(−iωt)f.
Unter glatten Lösungen und verschwindendem Randfluss ist die Energie
E=∫[e^q|Ψ_t|²+e^s|∇Ψ|²+D P+E_coeff] erhalten; E_coeff enthält
die positiven kinetischen, Gradienten- und Massenterme aus Abschnitt 3.
Der Materieenergieaustausch lautet bei räumlich variablen Koeffizienten
dE_m/dt=∫[−J_q q_t−J_s s_t]; der Koeffizientensektor kompensiert ihn.

Für q=−4y, s=0 reproduziert L_m exakt den exponentiellen Materieteil
aus V1–V6. **Nicht** reproduziert ist damit die frühere Gravitationswirkung;
für neue gekoppelte Systeme sind Existenz, Stabilität, Kapazität und
Plateausatz separat zu beweisen. Keine automatische Übertragung.

## 5. Gemeinsame diskrete Zeitregel (V12-005)

Auf einem festen endlichen Graphen mit lokalen Zellen/ Kanten, Dirichlet-
oder kompatiblen Randbedingungen, repräsentiere Ψ_x als z_x∈R².
Wähle positive Knoten- und Zellgewichte (hier auf 1 normiert), lokale
Kantenloggewichte s_e=(s_x+s_y)/2, und den Hamiltonian

H=T_m+T_c+U,
T_m=Σ e^(−q_x)|p_x|²/4,
T_c=Σ [P_qx²/(2M_q)+P_sx²/(2M_s)],
U=Σ_e C_h e^(s_e)|z_x−z_y|²
  +Σ_x exp((q_x+3s_x)/2)P(|z_x|²)+U_coeff(q,s).

U_coeff enthält lokale Kanten-Gradienten, s-Massenterme und ggf. Dirichlet-
Beiträge. M_q,M_s>0. T_m-Fluss: q,s,p unverändert,
z_x←z_x+δ e^(−q_x)p_x/2,
P_qx←P_qx+δ e^(−q_x)|p_x|²/4. T_c-Fluss: nur q,s driften.
U-Fluss: alle Orte fest, Impulse erhalten den Gradienten-Kick −δ∇U.
Die symmetrische Komposition

Φ_δ=U(δ/2) T_c(δ/2) T_m(δ) T_c(δ/2) U(δ/2)

(chronologische Schreibweise) ist exakt umkehrbar, symplektisch,
unter üblichen Glattheitsannahmen von zweiter Ordnung auf festen Graphen
und erhält Q=−Σ(z_x1 p_x2−z_x2 p_x1) exakt. Beweis: Jeder Teil-Hamiltonian
ist U(1)-invariant; alternativ erhalten zentrale Potentialkicks,
paarweise Kantenkicks und parallele Drifts die Summe der Drehimpulse.
Ein Schritt hat einen endlichen strukturellen Abhängigkeitsradius
(höchstens zwei Graphkanten für alle Variablen bei nächstlokalem U).
Damit ist eine gemeinsame **lokale Zeitregel** konstruiert. Sie ist
nicht als exakt energieerhaltend auszugeben: im Allgemeinen
H(Φ_δ X)≠H(X); bei glatten beschränkten Trajektorien ist der globale
Fehler O(δ²) auf festen Zeitintervallen. Keine bewiesene lichtkegelgenaue
Kausalität oder gitterunabhängige Stabilitätsgrenze. Beide sind offen.
Die mitgelieferte Python-Implementierung verwendet dimensionslose
Graphparameter; sie ist ein Reproduktionstest, keine physikalische Simulation.

## 6. Universelle Kopplung und Elektrodynamik (V12-006)

Als kovarianten Vergleich, nicht Herleitung, wähle für alle Materiearten
dieselbe rekonstruierte Metrik. Maxwell-Wirkung
−(1/4)√(−g) g^{μα}g^{νβ} F_{μν}F_{αβ},
F=dA_em; Eichsymmetrie A_em→A_em+dχ.
Für g=diag(−A²,B,B,B) ergibt sich
L_EM=(1/2)[(√B/A)|E|²−(A/√B)|B_mag|²].
Die Koeffizienten sind reziprok und ergeben dieselbe charakteristische
Geschwindigkeit A/√B=√(b_space/a). Die konforme Skala bleibt wegen der
Maxwell-Konforminvarianz in 4D nicht messbar allein durch den Nullkegel.
Metrische gemeinsame Kopplung liefert ein konsistentes Referenzmodell,
ist aber zusätzlich angenommen. Eine diskrete U(1)-Eichdynamik und
gemeinsame physikalische Uhrnormierung sind nicht implementiert.
Zwei unterschiedliche Materiekoeffizienten aus V11 bleiben ein Gegenbeispiel
gegen automatische Universalität.

## 7. Optischer Zweig und Masse (V12-007)

Λ_++Λ_−=12/h². Deshalb hat im zeitkontinuierlichen Modell nahe k=0
ω_+²=12v_c²/h²−v_c²|k|²+O(h²|k|⁴).
Die negative Krümmung widerspricht der gewöhnlichen KG-Massenschale.
Die monotone Leapfrog-Frequenzabbildung im strikt stabilen Bereich
erhält dieses Vorzeichen. Eine positive, lokale Onsite-Masse m² im
Graphoperator verschiebt dagegen beide Zweige; der akustische Zweig
besitzt dann ω_-²=m²+v_c²|k|²+O(h²|k|⁴). Dies ist eine neue explizite
Modellwahl, keine Entstehung von Masse aus der optischen Lücke.
Für festes m und h→0 divergiert die optische Frequenz wie 1/h.
Der spektrale Projektor enthält S/|S| und ist bei S=0 nicht global glatt;
ein ausschließlich akustischer lokaler mikroskopischer Sektor folgt
daraus nicht. Der Massenterm verändert außerdem die CFL-Grenze:
δ²(m²+12v_c²/h²)<4.

## 8. Beschränkte Orientierungs-Homogenisierung (V12-008)

Zusätzlicher Satz für ein **abstraktes gemeinsames Fourierfaser-Modell**:
Fixiere endlich viele k, c=1, T<∞. Erlaube beliebige messbare
R(t)∈SO(3) in S(t,k)=Σ exp(ih k·R(t)n_j). Die Matrix K_h(t,k) aus V11
wirkt jeweils auf dieselbe zweikomponentige Faser; dies ist keine
bewegte räumliche Gitterkonstruktion. In der festen Basis e±=(1,±1)/√2
hat K_h folgende gleichmäßig-in-R Struktur:

K_aa=|k|²+O(h²), K_oo=12/h²−|k|²+O(h²), K_ao=O(h) (rein imaginär).

Beweis: Re S/4=1−h²|k|²/6+O(h⁴), Im S/4=O(h³),
durch Momentidentitäten unabhängig von der Orientierung.
Für u''+K_h(t)u=0, akustisch präparierte Daten a(0),a'(0)
fest und o(0)=o'(0)=0, Duhamel relativ zu den festen Oszillatoren
mit Frequenz |k| und Ω_h=√(12/h²−|k|²). Schreibe
A=sup_{[0,T]}|a|, O=sup|o|. Für h hinreichend klein:
O≤C_T h² A+C_T h³ O, da |sin(Ω_h t)/Ω_h|=O(h);
A≤C_T+C_T h² A+C_T h O (für k=0 nutze den Kernel t).
Absorption ergibt A=O(1), O=O(h²), und
sup|a−a_cont|=O(h²). Ebenso a'−a'_cont=O(h²), o'=O(h).
Für endlich viele feste Moden folgt derselbe O(h²)-Fehler in jeder
festen Fourier-H^s-Norm der Feldwerte, unabhängig von der
Umschaltfrequenz der messbaren R(t). Dies verwendet keine Haar-Annahme.
Verallgemeinerung auf tatsächliche, räumlich veränderliche Graphen,
alle Frequenzen, gekoppelte Koeffizienten und zeitdiskrete Rotation
bleibt offen. Die V11-Mittelung der Eigenwerte darf nicht mit
Homogenisierung der Dynamik gleichgesetzt werden.

## 9. Tensorpolarisationen, Eichsymmetrie und Constraints (V12-009)

Für k≠0 sei P=I−kkᵀ/|k|². Auf symmetrischen Matrizen bildet
TT(T)=PTP−(1/2)P tr(PTP) einen idempotenten Projektor auf
transversale spurfreie Tensoren. In einer orthonormalen Basis mit
k parallel z ist der Bildraum [[p,q,0],[q,−p,0],[0,0,0]], Dimension 2.
Abschnitt 2 stellt beide algebraisch dar. Wählt man für das TT-Feld
eine freie Wellenwirkung mit positiver Energie, erhält man zwei
propagierende Referenzmoden. Der Projektor ist räumlich nichtlokal
und die Beschränkung ist zusätzlich gewählt; weder die diffeomorphe
Eichsymmetrie noch Hamilton-/Impulsconstraints oder ihre algebraische
Schließung folgen aus den Kantengewichten. Eine solche Herleitung,
die korrekte universelle Quellkopplung und die Zahl physikalischer
Freiheitsgrade der vollständigen SSZ-Dynamik bleiben offen.

## 10. Formalisierung, Testgrenzen und offene Verpflichtungen (V12-010)

Die 22 neuen Lean-Entwürfe sind algebraische Teilbeweise. Keine der acht
ursprünglichen Zielpropositionen oder FinitePlateauTarget wird geändert
oder geschlossen. Das Dossier enthält analytische Herleitungen
und explizite zusätzliche Voraussetzungen, keine unabhängige Begutachtung.
Die Rechenkontrollen prüfen ausgewählte Identitäten und Beispiele,
nicht die vollständigen analytischen Sätze. Die mitgelieferten V11-PDFs
bleiben unverändert (V10-Deckblatt mit angehängtem V11-Nachtrag);
eine neu gesetzte V12-Gesamt-PDF ist nicht Bestandteil dieses ZIP.

Priorität: universelle kovariante Wirkung mit Constraints; gitterunabhängiger
gekoppelter Kontinuumslimes; physikalische Zuordnung der vier Segmente;
exakter Lean-/Nanoda-Replay aller bisherigen Quellen, acht Hauptziele
und Plateausatz. Keine experimentelle Bestätigung oder Prioritätsbehauptung.
