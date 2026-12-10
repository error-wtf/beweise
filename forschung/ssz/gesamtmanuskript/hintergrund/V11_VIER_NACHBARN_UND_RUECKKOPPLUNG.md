# V11 – Vier-Nachbarn-Traversal, effektive Tensordichte und Rückkopplung

Rekonstruierte Erweiterung von V10, 09.12.2026. Grundlage sind der bereitgestellte V11-Ausgangstext und der fünfseitige Forschungsnachtrag; beide sind unverändert in `reference/V11_quellen/` archiviert. Das vorliegende Dossier präzisiert die Annahmen und ergänzt reproduzierbare Rechenkontrollen. Die ursprüngliche V11-ZIP-Datei liegt nicht vor. Die neue Lean-Datei ist eine eigenständige Rekonstruktion algebraischer Brücken, nicht die behauptete ursprüngliche Datei.

## 1. Vier Nachbarn

Seien n_j=(±1,±1,±1)/√3 mit Vorzeichenprodukt +1, h>0. A=h span_Z(n_1−n_4,n_2−n_4,n_3−n_4), B=A+hn_4. Die rohe Differenzmatrix mit Zeilen (2,2,0),(2,0,−2),(0,2,−2) hat Determinante 16. In der Differenzbasis hat n_4 die Koordinaten (−1/4,−1/4,−1/4), weil die Richtungen sich zu null addieren. Daher A∩B=∅. Die Kanten verbinden x∈A mit x+hn_j∈B, und jeder B-Knoten besitzt genau die vier inversen Kanten. Dies ist ein Diamantgraph, kein Beweis, dass vier SSZ-Wellenphasensegmente vier räumliche Gitterkanten sein müssen.

Der positive Operator K_h=(3/(2h²))Σ_{y~x}(u_x−u_y) hat quadratische Form (3/(2h²))Σ_{e={x,y}}|u_x−u_y|². Im Fourierbild, mit S=Σ exp(ih k·n_j), lautet der Block (3/(2h²))[[4,−S],[−conj S,4]]. Die Eigenwerte sind Λ±=3(4±|S|)/(2h²). Der optische Zweig ist positiv und hat bei k=0 die Eigenzahl 12/h². Die beiden Zweige können sich bei S=0 berühren: keine Behauptung einer globalen Bandlücke zwischen ihnen.

## 2. Dispersion und Kontinuum

Schreibe M_m=Σ(k·n_j)^m/4. Dann M_1=0, M_2=|k|²/3. Für z=S/4 gilt

- Re z=1−h²M_2/2+h⁴M_4/24−h⁶M_6/720+O(h⁸|k|⁸),
- Im z=−h³M_3/6+h⁵M_5/120+O(h⁷|k|⁷).

Da Re z nahe eins liegt, folgt |z|=Re z+(Im z)²/(2 Re z)+O((Im z)^4). Daraus folgt

Λ_−=|k|²−h²M_4/4+h⁴(M_6/120−M_3²/12)+O(h⁶|k|⁸).

Für Haar-Orientierungsmittel gelten E M_4=|k|⁴/5, E M_6=|k|⁶/7, E M_3²=4|k|⁶/315 (M_3=2xyz/√3 und E x²y²z²=1/105 auf S²). Daher ergibt sich der Koeffizient 1/840−(4/315)/12=1/7560. Das ist die Mittelung der akustischen Eigenwerte, nicht die effektive Entwicklung zeitlich wechselnder Gitter. Für V10 lautet der entsprechende Symbolkoeffizient 1/840. Nur dieser Koeffizient ist um Faktor neun verschieden.

Leapfrog: sin²(ωΔt/2)=v_c² Δt² Λ/4. Weil Λ≤12/h² und das Maximum bei k=0 im optischen Zweig erreicht wird, ist 0<r=v_cΔt/h<1/√3 die strikte Stabilitätsbedingung. Der akustische Nullmodus ist linear in t; am Rand kann auch der optische k=0-Modus linear wachsen (alternierende Vorzeichen). Aus der arcsin-Entwicklung folgt ω²/v_c²=|k|²+h²(r²|k|⁴/12−M_4/4)+O(h⁴|k|⁶). M_4(e)≥1/9 erzwingt im strikten CFL-Bereich einen negativen führenden Korrekturterm für k≠0.

Kontinuumssatz (homogen, feste endliche Fourierbandbreite, kompatibler periodischer Torus, akustisch präparierte Daten): Für jede feste Nichtnullmode ω_h=v_c|k|+O(h²). Die Lösungen A_k cos(ω_h t)+B_k sin(ω_h t)/ω_h hängen auf festen Zeitintervallen Lipschitz-stetig von ω_h ab. Da arg S=O(h³), ändert der normierte akustische Eigenvektor (S/|S|,1)/√2 die Ordnung nicht; die Präparation und Interpolation werden in diesem Eigenvektorsystem vorgenommen. Die endliche gewichtete Fourier-Summe liefert O(h²) in jeder festen H^s-Norm, der Nullmodus wird exakt reproduziert. Das beweist keinen beliebig hochfrequenten oder variabel gewichteten Kontinuumslimes.

## 3. Abhängigkeitsfront und Steifigkeit

Nach zwei Graphschritten sind die möglichen Verschiebungen h(n_i−n_j); ihre konvexe Hülle ist ein Kuboktaeder. Für eine Einheitsrichtung e mit sortierten absoluten Komponenten p≥q≥s≥0 gilt max(e·n_j)−min(e·n_j)=2(p+q)/√3. Die Stützfunktion des asymptotischen strukturellen Abhängigkeitsbereichs ergibt v_dep=h(p+q)/(√3 Δt). Da p²+q²+s²=1, 2pq≥s² und (p+q)²≤2(p²+q²), liegt v_dep/v_c in [1/(√3r),√2/(√3r)]. Der strukturelle Bereich ist größer als der Kontinuumskegel. Das ist keine Aussage über reale Überlichtsignale oder beobachtbare Signalstärke.

Für konstante positive Kantengewichte b_j, gleiche zeitliche Masse a auf beiden Untergittern, W=Σ b_j, v=Σ b_j n_j, S_b=Σ b_j exp(ih k·n_j), ersetzt W den Diagonalwert 4 und S_b den Eintrag S. Aus der Entwicklung |S_b|²=W²−h²[WΣ b_j(k·n_j)²−(k·v)²]+O(h⁴) folgt

C=(3/4)(Σ b_j n_j n_j^T−vv^T/W).

Für jedes k gilt die exakte Paarvarianz-Identität

k^T C k=(3/(4W))Σ_{i<j} b_i b_j [k·(n_i−n_j)]².

Bei positiven Gewichten ist die Form strikt positiv für k≠0, da die Differenzen R³ aufspannen. Für b_j=b folgt C=b I. Der Relaxationsterm entsteht aus dem akustischen Eigenwert und darf nicht weggelassen werden. Der Kegel ist −aξ_0²+ξ^TCξ=0. Nur bei absolut normierter kovarianter kinetischer Dichte H=diag(−a,C) ist die V10-Metrikrekonstruktion g=√(−det H)H^−1 physikalisch anwendbar.

### Tensorobstruktion

Für b_j=b+εd_j gilt v=εΣ d_j n_j. Also δC=(3/4)Σ d_j n_j n_j^T, mit identischen Diagonalelementen Σ d_j/4. Eine infinitesimale gemeinsame Rotation ändert bI in erster Ordnung nicht. Die Pluspolarisation δC_xx=−δC_yy≠0 ist damit für Wellen entlang z unmöglich, ein xy-Scherterm hingegen beispielsweise für (d_1,d_2,d_3,d_4)=(d,−d,−d,d). Die lineare Metrikrekonstruktion ergänzt nur eine gemeinsame Spuränderung und behebt den fehlenden diagonalen traceless-Modus nicht. Dieser Ausschluss betrifft feste Tetraederorientierung und vier skalare Gewichte, nicht alle denkbaren SSZ-Modelle.

## 4. Dynamische Rückkopplung

Auf einem festen endlichen ungerichteten Graphen, C_h=3/(2h²), setze a_x=exp(q_x), b_e=exp(s_e), M_q,M_s>0, V∈C² zeitunabhängig und V≥0. Die Lagrangefunktion lautet

L=½Σ_x a_x u̇_x²−(C_h/2)Σ_e b_e(u_x−u_y)²+(M_q/2)Σ q̇_x²+(M_s/2)Σ ṡ_e²−V.

Die unabhängige Variation liefert

- d(a_x u̇_x)/dt+C_hΣ_{y~x} b_xy(u_x−u_y)=0,
- M_q q̈_x=½ a_x u̇_x²−V_{q_x},
- M_s s̈_e=−(C_h/2)b_e(u_x−u_y)²−V_{s_e}.

Die Energiebilanz folgt direkt durch Multiplikation der Materiegleichung mit u̇_x und Paarung jeder ungerichteten Kante genau einmal. Mit E_m=½Σ a_x u̇_x²+(C_h/2)Σ_e b_e(u_x−u_y)² gilt Ė_m=−½Σ ȧ_x u̇_x²+(C_h/2)Σ_e ḃ_e(u_x−u_y)². Die Koeffizientengleichungen, multipliziert mit q̇_x und ṡ_e, ergeben die entgegengesetzte Bilanz, da ȧ=a q̇ und ḃ=b ṡ. Folglich bleibt E=E_m+½M_qΣ q̇²+½M_sΣ ṡ²+V erhalten.

Ist V koerziv, so begrenzt die Energie q,s und deren Geschwindigkeiten. Auf einem festen endlichen Graphen sind folglich a,b nach oben und weg von null beschränkt, u̇ beschränkt, u auf jedem beschränkten Zeitintervall beschränkt. Der lokale ODE-Fortsetzungssatz liefert globale Existenz in beiden Zeitrichtungen. Die Konstanten sind gitterabhängig. Keine Behauptung eines gitterunabhängigen globalen Kontinuumssatzes. Die Parameter M_q,M_s,V sind gewählt, nicht fundamental aus SSZ abgeleitet.

## 5. Universelle Kopplung, Gravitation, optische Gegenprobe

Zwei reversible Materiefelder können auf demselben Graphen verschiedene Verhältnisse b/a haben. Isotropie und Energieerhaltung erzwingen daher keinen universellen Kegel. Eine Einstein-Hilbert-Wirkung in der Variable H über g(H)=√(−det H)H^−1 ist eine invertierbare Feldumdefinition in vier Dimensionen, kein unabhängiger mikroskopischer Beweis der Einstein-Gleichungen. Für n_GR=(1+U/2)^3/(1−U/2) und n_exp=e^{2U} liefert der bereits im V10-Basispaper ausgearbeitete Lichtablenkungstest α_exp−α_GR=(π/4)(GM/(dc²))²+O((GM/(dc²))³), bei asymptotischem Stoßparameter d. Das ist eine bedingte Modellvorhersage und keine Messung.

## 6. Formale Grenzen

Die neuen 20 algebraischen Lean-Entwürfe sind keine formale Implementierung des Fourier-, ODE- oder Homogenisierungssatzes. Die acht ursprünglichen Hauptzieltypen, der zusätzliche Plateausatz und der kritische Endpunkt bleiben offen. Ebenso die universelle Materiekopplung, tensorielle Dynamik und empirische Prüfung. Die bereitgestellten historischen PDF-Angaben zu früheren Tests werden nicht als neue Replays ausgegeben. Die neuen Tests sind in `reference/check_results_v11.txt` separat dokumentiert.
