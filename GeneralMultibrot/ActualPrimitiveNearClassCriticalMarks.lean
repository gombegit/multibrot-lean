/- Exact original critical marks in the actual virtual corrected
cycle. The normalized hybrid limit contains both 0 and 1.
The original parameter may be outside its Multibrot set; no
original fill or further return is inferred. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassCorrectionExistence
public import GeneralMultibrot.ActualPrimitiveLinkedPaths
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveNearClassCorrectionExistence
open GeneralMultibrot.ActualPrimitiveLinkedPaths
namespace GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
set_option maxHeartbeats 2600000

theorem actual_normalized_hybrid_critical_value {d:ℕ}(hd:2≤d)
    {p:ℕ→ℕ}{c Z:ℕ→ℂ}
    (hZ:∀j,Z j=(criticalIter d (c j))^[p j] 0)(hZ0:∀j,Z j≠0)
    {K N:Set ℂ}(hK0:0∈K)(hKN:K⊆N)
    {g:ℂ→ℂ}(hConv:TendstoLocallyUniformlyOn
      (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) g atTop N)
    {a:ℂ}{J:ℂ≃ₜℂ}(hJ:J ''K=filledJuliaSet d a)
    (hConj:∀z∈K,J (g z)=criticalIter d a (J z)):
    g 0=1∧(1:ℂ)∈K:=by
  have h0:g 0=1:=tendsto_nhds_unique (hConv.tendsto_at (hKN hK0))
    (tendsto_const_nhds.congr fun j=>by rw[mul_zero,←hZ j,div_self (hZ0 j)])
  have h1:g 0∈K:=actual_hybrid_core_image hd hJ hConj ▸ mem_image_of_mem g hK0
  exact ⟨h0,h0▸h1⟩

theorem actual_virtual_cycle_original_marks {d p:ℕ}(hp:0<p){c Z:ℂ}
    (D:AdmissibleSource d p c){K:Set ℂ}{b e:ℝ}
    (T:ActualCycle d p c D Z K b e)(h0:0∈K):
    let F:=criticalIter d c∘T.φ
    let A:=(fun z:ℂ=>Z*z) ''K
    (∀i≤p,F^[i] 0=criticalOrbit d c i)∧
      (∀i<p,criticalOrbit d c i∈F^[i] ''A)∧
      criticalOrbit d c p∈A∧Config d p c:=by
  let F:=criticalIter d c∘T.φ
  let A:=(fun z:ℂ=>Z*z) ''K
  have hA0:(0:ℂ)∈A:=⟨0,h0,by simp⟩
  have he:∀i≤p,F^[i] 0=criticalOrbit d c i:=by
    intro i hi
    by_cases hzi:i=0
    · simp[hzi]
    · have h:=actual_pseudo_source_iterate D T.source T.off 0 D.zero i (by omega) hi
      rw[T.fix] at h
      exact h
  have hMark:∀i≤p,criticalOrbit d c i∈F^[i] ''A:=by
    intro i hi
    rw[←he i hi]
    exact mem_image_of_mem _ hA0
  have hEnd:criticalOrbit d c p∈A:=by
    have hRet:F^[p] '' A=A:=T.returnEq
    rw[←hRet]
    exact hMark p le_rfl
  have hAeq:A=F^[0] ''A:=by simp
  refine ⟨he,fun i hi=>hMark i hi.le,hEnd,?_,?_⟩
  · intro i j hne hEq
    exact disjoint_left.1 (T.phaseDisjoint i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne hne))
      (hMark i.val i.isLt.le) (hEq.symm▸hMark j.val j.isLt.le)
  · intro i hi hEq
    have hne:0≠i.val:=ne_of_lt hi
    exact disjoint_left.1 (T.phaseDisjoint 0 hp i.val i.isLt hne)
      (hAeq▸hEnd) (hEq.symm▸hMark i.val i.isLt.le)

end GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
