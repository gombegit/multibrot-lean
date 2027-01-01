/- Actual all positive critical values in an ambient compact cap
are retained by every chosen strip pruning, because every
positive critical orbit point lies in the actual periodic petal
cycle. This applies unchanged to both fat and selected thin tree.
-/
module
public import GeneralMultibrot.ActualDLActualTree
public import GeneralMultibrot.PolynomialCovering
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLPrunedCriticalValues
set_option maxHeartbeats 900000

/-- Each actual positive critical orbit point in the supplied cap
survives EVERY selected strip pruning. -/
theorem actual_tree_retains_critical_values {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K E:Set ℂ}
    (G:Level (n:=n) hd c y A B K)(m i₀ t:ℕ):
    E∩criticalValueSet d c t⊆Tree G m i₀ E:=by
  intro z hz
  obtain ⟨r,hr,rfl⟩:=hz.2
  let f:=criticalIter d c
  have h0:f 0=c:=by change (0:ℂ)^d+c=c;rw[zero_pow (by omega:d≠0),zero_add]
  have hr₀:1≤r:=hr.1
  have hCrit:criticalOrbit d c r=f^[r-1] c:=by
    change f^[r] 0=f^[r-1] c
    rw[←h0,←iterate_succ_apply,show (r-1).succ=r by omega]
  refine ⟨hz.1,?_⟩
  intro k i _ hBad
  rw[hCrit,←iterate_add_apply] at hBad
  exact hBad.2 (actual_phase_strip_membership G i _ G.critical hBad.1)

/-- Both genuine DL trees retain all actual postcritical values
inside the same chosen original cap, independent of selected
residue or absolute period. -/
theorem actual_fat_thin_retain_critical_values {d n N:ℕ}{hd:2≤d}{c y z:ℂ}{A B C D:ℝ}{K L E:Set ℂ}
    (G:Level (n:=n) hd c y A B K)(H:Level (n:=N) hd c z C D L)(m i₀ t:ℕ):
    E∩criticalValueSet d c t⊆Tree G 1 0 E∧
    E∩criticalValueSet d c t⊆Tree H m i₀ (Tree G 1 0 E):=by
  have hT:=actual_tree_retains_critical_values (E:=E) G 1 0 t
  exact ⟨hT,fun z hz=>actual_tree_retains_critical_values H m i₀ t ⟨hT hz,hz.2⟩⟩

end GeneralMultibrot.ActualDLPrunedCriticalValues
