# Carmen Core 0.1 – mathematische Rekonstruktion und Beweisgrenzen

9. Dezember 2026. **Entwurf zur Freigabe.** Primäre Basis ist das vom Nutzer
bereitgestellte Originalarchiv `SSZ(3).zip`, unverändert als `reference/SSZ_Originalquellen.zip`.
V1–V12 sind weder importiert noch als physikalische Voraussetzungen verwendet.
Das Quellenregister nennt für alle 26 PDFs den Bearbeitungsumfang. Die
mathematischen Sätze sind neue Lean-Quelltextentwürfe; kein Kernelzertifikat.

## 1. Grundstruktur und Zeit

Das Grundlagenpapier (S. 3–5) verwendet eine Vierteldrehung und N0=4.
Wir definieren n als natürlichen Ereignisindex, j=n mod 4 und θ=nπ/2.
Die Fortschaltung schließt nach vier Schritten. Der erste positive Rückkehrindex
ist 4. Das ist eine Konsequenz der Definition, keine Herleitung der physikalischen
Notwendigkeit der Vierzahl. Jeder positive ganzzahlige Zyklus m besitzt dieselbe
Periodizität mit m anstelle von 4.

Ein Phasenlabel allein kann keine streng monotone Uhr sein: F(j(0))=F(j(4)).
Auch mit einem entfalteten Index bleibt die Zeitdimension unbestimmt:
positive Dauern a und b pro Ereignis ergeben unterschiedliche Gesamtzeiten
4a und 4b bei derselben Phasenstruktur. Absolute Dauer erfordert eine Kalibrierung.

## 2. φ-Wachstum

Aus φ=(1+√5)/2 folgt φ²=φ+1 und φ>1. Für R_n=R_0φ^n
gilt R_(n+1)=φR_n und R_(n+4)=φ⁴R_n. Der Phasenzustand kehrt zurück,
der positive Skalierungszustand dagegen nicht. Die Fibonacci-Rekursion
R_(n+2)=R_(n+1)+R_n ist eine Konsequenz des gewählten Wachstums.
Umgekehrt ist φ der eindeutige positive konstante Multiplikator, sofern diese
Rekursion zusätzlich gilt und R_0≠0 ist.

Die kontinuierliche Form R(θ)=R_0 exp[(2θ/π)log φ] ist die ursprüngliche
positive-Basis-Potenzform. Aus exp(x+y)=exp(x)exp(y) folgen Viertel- und
Vollturn-Skalierung und der logarithmische Wachstumsindex. Die physikalische
Bedeutung des Parameters R und die Konversion zu Sekunden sind offen.
Die mathematische Konstante π ist nicht 2φ; eine effektive Umfangsgröße
muss als andere Observable definiert werden.

## 3. Operationale Zeitsegmentierung

Definiere N_eff als Summe der vier positiven normierten Latenzen ℓ_j.
N_eff muss nicht ganzzahlig sein und ist nicht die Zahl der Phasenlabels.
S=N_eff/4, Ξ=S−1, D=4/N_eff. Bei einer unabhängig bestimmten
Referenzzeit t0 ist D=(4t0)/(N_eff t0). Die Dimensionslosigkeit der
Verhältnisse und die Nichtidentifizierbarkeit von Einzel-Latenzen werden
gezeigt. Diese Uhrenkonvention ist ein Vorschlag, kein aus Phase abgeleitetes
Gesetz. Die ältere Frequenzformel f=N/4 wird dimensionskonsistent als
f_struct=f0 N/4 notiert; die spätere Uhrenkonvention lautet
f_clock=f0 4/N. Sie sind reziprok normiert und können bei positivem f0,N
nur bei N=4 dieselbe Größe sein. Ebenso können E=h f (N/4) und E=h f
für h,f≠0 und N≠4 nicht dieselbe Energie bezeichnen. Die Originalkonventionen
bleiben im Quellenarchiv unverändert. Die Unterscheidung ist Carmen vorzulegen.

## 4. Photon und Frequenz

Bei einem stationären transportierten Signal mit Koordinatenfrequenz f und
Uhrenrate D gilt f_loc=f/D. Für Emission N und Beobachtung M entsteht
f_loc(M)/f_loc(N)=M/N. Für identische Referenzuhren dagegen ergibt sich
f_clock(M)/f_clock(N)=N/M. Diese Vergleiche sind nicht identisch.
Wenn beide Quotienten dasselbe Messverhältnis bezeichnen, folgt bei N,M>0
zwingend N=M. Eine lokale Nachstimmung f_coord=f0 D würde in diesem
eng definierten Modell jeden lokalen Shift aufheben. Das beweist weder
allgemeine Photonendynamik noch stationäre Killing-Symmetrie aus Phase.

## 5. Frequenzvergleich und Krümmung

Die Originaldefinition des Dreiecksresiduums in Frequency-Based Curvature
Detection (S. 3) ergibt für dieselben drei positiven Frequenzen a,b,c:
log(a/b)+log(b/c)+log(c/a)=0. Diese Identität ist unabhängig von der
Raumzeit. Ein Nichtnullresultat ist mit drei solchen bloßen Endpunktquotienten
unvereinbar. Für getrennte Messpfade oder Ereignisse kann man stattdessen
eine gerichtete Vergleichsgröße d(i,j) definieren. Auf einem vollständigen
Vergleichsgraphen ist die Schließung aller Dreiecke äquivalent zur Existenz
eines Potentials p mit d(i,j)=p(i)−p(j): aus dem Dreieck (i,i,i) folgt
d(i,i)=0; (i,j,i) liefert Antisymmetrie; mit einem Anker o folgt
d(i,j)=d(i,o)−d(j,o). Das Residuum ist invariant unter lokalen additiven
Potentialverschiebungen. Nichtintegrabilität eines Messgraphen ist nicht
automatisch ein Riemann-Tensor. Physikalische Transportgesetze, Messpfade
und Fehlerkontrolle müssen unabhängig angegeben werden.

## 6. Innere/äußere Segmentierung

Das Produktmodell D(i,o)=1/(i o) wird bedingt untersucht. Eine einzige
Uhrenrate trennt i und o nicht: (ki,o/k) liefert denselben Wert.
Für eine zweidimensionale Messfamilie D(x,y) ist die Rechteckbedingung
D(x,y)D(x0,y0)=D(x,y0)D(x0,y) bei nichtnulligem Referenzwert
äquivalent zu einer Rang-eins-Faktorisierung. Nach Referenznormierung ist
diese eindeutig, sofern ein nichtnulliger zweiter Faktor verfügbar ist.
Das gibt ein prüfbares Separabilitätskriterium. Die spezielle Wahl
i=γ aus SR und o=k(Φ) ist die Annahme aus dem Grundlagenpapier S. 9;
sie wird nicht aus der Viertelphase abgeleitet.

## 7. Traversal und radiale Phasenlatenz

Aus dem ursprünglichen v_g=L f/N folgen v_g/f=L/N und E=h v_g N/L
bei der separat angenommenen Planckrelation E=h f. Das Längenmaß L
wird nicht hergeleitet. Die atomare Wellenlängenrechnung
N'=N0 λ'/λ reproduziert f'=c/λ', wenn f=c/λ als Eingabe eingesetzt
wird; dies ist eine Substitution, keine unabhängige Spektralvorhersage.

RSG (Maxwell-Papier, S. 2–3 und Anhang S. 11) trennt räumliche Skalierung
und Uhrenrate. In einer zusätzlich angenommenen statischen radialen Metrik
mit Längenfaktor Lr und Lapse D ist der optische Faktor s_opt=Lr/D.
Die Gleichsetzung s_opt=Lr impliziert D=1, sofern Lr≠0.
Ist s_opt=S und D=1/S, folgt Lr=1. Daher darf eine optische Phase
nicht als unabhängig bestimmter räumlicher Metrikkoeffizient ausgegeben
werden. Nur die algebraischen Konsequenzen und endliche Pfadadditivität
werden hier formalisiert, nicht der volle Maxwell- oder WKB-Operator.

## 8. Sagnac

Die Originalarbeit benutzt T±=T/(1∓β), T=L/c. Bei |β|<1 ergeben sich
Summe 2T/(1−β²), Differenz 2Tβ/(1−β²) und bei T≠0 das normierte
Signal β. Die geometrische endliche Korrekturreihe besitzt den exakten
Rest Tβ^n/(1−β); im Bereich |β|<1 geht dieser gegen null.
Ein gemeinsamer Detektor-Uhrenfaktor fällt aus dem normierten Signal heraus.
Die properen Zeiten bei zusätzlich angenommenem SR-Faktor √(1−β²)
sind von der Koordinatenzeit zu unterscheiden. Dies setzt keine Rotation
der Photonenphase im physikalischen Raum voraus.

## 9. Von vier Phasen zum Zustandsraum, nicht zum vorgegebenen Gitter

Vier abstrakte orthogonale Labels e_j in R^4 mit Standardskalarprodukt
erzeugen zentrierte Vektoren u_j=4e_j−1. Mit Gramprodukt
⟨u_i,u_j⟩/12 sind die Diagonalen 1 und die Offdiagonalen −1/3.
Die Vektoren liegen in der Hyperfläche Σx=0, die durch (a,b,c,−a−b−c)
exakt parametrisiert wird. So entsteht der dreidimensionale relative
Zustandsraum ohne vorausgesetzte physikalische Raumachsen.

Aber eine bloße C4-Symmetrie erlaubt die ganze Gram-Familie
G(p,q) mit Nachbarwert p und Gegenwert q. Zentrierung fordert q=−1−2p.
Die Eigenwerte lauten 0, 2+2p (zweifach) und −4p. Das entsprechende
quadratische Formular ist für −1≤p≤0 positiv semidefinit und auf
dem zentrierten Nichtnullraum für −1<p<0 strikt positiv. Für p=0,q=−1
ist die Realisierung sogar zweidimensional. Der reguläre Tetraeder
folgt erst aus der zusätzlichen Gleichberechtigung aller Paare p=q.
Die Vierzyklus-Transformation (a,b,c)↦(−a−b−c,a,b) hat Determinante −1,
kann also nicht als eine einzelne orientierungserhaltende 3D-Rotation
identifiziert werden. Dies sind konkrete Gegenmodelle zur automatischen
Raumemergenz, keine Widerlegung einer anders spezifizierten Dynamik.

## 10. Grenzen der Dynamik und des Materiepostulats

Ein scalarer, unter Spiegelung unveränderter Segmentierungsunterschied
kann ohne zusätzliche richtungsselektierende Daten keine eindeutige
nichtnullige spiegelungsungerade Bewegung bestimmen. Die beiden
Geschwindigkeiten v und −v haben identischen quadratischen Faktor.
Zwei unabhängige Ausgangskoordinaten können über eine gewöhnliche
differenzierbare Abbildung keine lokale differentielle Rangzahl 3
erzielen: die drei Gradienten liegen in einem zweidimensionalen
Zeilenraum. Formalisiert ist das algebraische Determinantenlemma;
eine emergente topologische oder statistische Dimension wäre eine
andere Fragestellung.

Die duale Skala c²/v ist involutiv und erfüllt v*v_dual=c²; für
0<v<c liegt sie über c. Das macht sie nicht zu einer physikalischen
Signalgeschwindigkeit. Eine elastische Energie K N s²/2 benötigt eine
dimensional bestimmte Kalibrierung K. Mit festem N und s lassen sich
durch Änderung von K verschiedene Energien erzeugen. Resonanz, Masse,
Erhaltung und Stabilität sind also nicht allein durch den Phasenzähler
festgelegt. Auch eine positive Lapse-Zahl ist noch kein Beweis über
globale kausale Horizonte oder Geodätenvollständigkeit.

## 11. Vorregistrierung und offene Physik

Das originale TestingCurvature verlangt eine eingefrorene Wirkung und
unabhängige Spektralprüfung. Ein gemeinsamer positiver Redshift multipliziert
alle Frequenzen mit demselben Faktor; relative Frequenzen und ihre Ordnung
bleiben unverändert. Eine echte Modenselektion ist daher mehr als
ein gemeinsamer Shift. Der eingefrorene P5-Operator wurde hier nicht
neu rekonstruiert und nicht numerisch getestet.

Die Ergebnisse sind analytische Bausteine und Ausschlusssätze.
Kein Beweis einer universellen Theorie, keine externe empirische Prüfung.
Insbesondere bleiben physikalische Zeit-, Raum-, Materie- und
Gravitationsemergenz offen. Keine zusätzlichen Axiome im Lean-Quelltext;
alle Modellannahmen werden als Definitionen oder Satzhypothesen angegeben.
