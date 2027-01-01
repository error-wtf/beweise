set -eu
mkdir control
cd control
echo 'theorem sentinel : False := by sorry' > Missing.lean
if lean -DwarningAsError=true Missing.lean; then exit 1; fi
cat > Hidden.lean <<'END'
axiom undeclaredPremise : False
theorem intermediate : False := undeclaredPremise
theorem sentinel : False := intermediate
#print axioms sentinel
END
lean -o Hidden.olean Hidden.lean | grep 'depends on axioms: \[undeclaredPremise\]'
leanexport Hidden -- sentinel > Hidden.export
echo '{"export_file_path":"Hidden.export","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true}' > Hidden.json
if nanoda_bin Hidden.json; then exit 1; fi
echo 'Negative controls completed'
