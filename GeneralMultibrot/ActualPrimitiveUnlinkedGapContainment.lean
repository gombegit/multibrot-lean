/- A closed circular set unlinked with another lies in the closure of
one complementary interval, provided it has a point outside the
first set. Compact real extrema construct the actual containing gap;
no lamination axioms enter this step. -/
module
public import GeneralMultibrot.ActualPrimitiveClosedPhaseUnlink
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSRelativeCircleOrder
namespace GeneralMultibrot.ActualPrimitiveUnlinkedGapContainment
set_option maxHeartbeats 1600000

theorem actual_closed_gap_containing_angle {A:Set ℂ}(hA:IsClosed A)
    (hUnit:A⊆{z:ℂ|‖z‖=1})(hNon:A.Nonempty)
    {t:ℝ}(ht:phaseAngle t∉A):
    ∃a b:ℝ,a<t∧t<b∧b≤a+1∧phaseAngle a∈A∧phaseAngle b∈A∧
      ∀s∈Ioo a b,phaseAngle s∉A:=by
  let Z:=phaseAngle ⁻¹'A
  have hZ:IsClosed Z:=hA.preimage (by unfold phaseAngle;fun_prop)
  let L:=Z∩Icc (t-1) t
  let P:=Z∩Icc t (t+1)
  obtain ⟨z,hz⟩:=hNon
  obtain ⟨r,hr,hR⟩:=actual_angle_in_one_turn (hUnit hz) t
  have hrZ:r∈Z:=by change phaseAngle r∈A; rwa[hR]
  have hPL:r∈P:=⟨hrZ,hr.1,hr.2.le⟩
  have hLL:r-1∈L:=by
    refine ⟨?_,⟨by linarith[hr.1],by linarith[hr.2]⟩⟩
    change phaseAngle (r-1)∈A
    rw[show r-1=r+((-1:ℤ):ℝ) by norm_num [sub_eq_add_neg],phaseAngle_add_int,hR]
    exact hz
  have hL:IsCompact L:=isCompact_Icc.of_isClosed_subset (hZ.inter isClosed_Icc) inter_subset_right
  have hP:IsCompact P:=isCompact_Icc.of_isClosed_subset (hZ.inter isClosed_Icc) inter_subset_right
  obtain ⟨a,ha,hMax⟩:=hL.exists_isMaxOn ⟨r-1,hLL⟩ continuous_id.continuousOn
  obtain ⟨b,hb,hMin⟩:=hP.exists_isMinOn ⟨r,hPL⟩ continuous_id.continuousOn
  have hat:a<t:=lt_of_le_of_ne ha.2.2 (fun e=>ht (e ▸ ha.1))
  have htb:t<b:=lt_of_le_of_ne hb.2.1 (fun e=>ht (e.symm ▸ hb.1))
  have ha1:a+1∈P:=by
    refine ⟨?_,⟨by linarith[ha.2.1],by linarith[ha.2.2]⟩⟩
    change phaseAngle (a+1)∈A
    rw[show a+1=a+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int]
    exact ha.1
  have hLen:b≤a+1:=hMin ha1
  refine ⟨a,b,hat,htb,hLen,ha.1,hb.1,?_⟩
  intro s hs hsin
  rcases le_or_gt s t with h|h
  · have hsL:s∈L:=⟨hsin,ha.2.1.trans hs.1.le,h⟩
    exact hs.1.not_ge (hMax hsL)
  · have hsP:s∈P:=⟨hsin,h.le,hs.2.le.trans hb.2.2⟩
    exact hs.2.not_ge (hMin hsP)

theorem actual_unlinked_closed_family_inside_gap {A B:Set ℂ}
    (hA:IsClosed A)(hUnitA:A⊆{z:ℂ|‖z‖=1})(hUnitB:B⊆{z:ℂ|‖z‖=1})
    (hNon:A.Nonempty){t:ℝ}(htB:phaseAngle t∈B)(htA:phaseAngle t∉A)
    (hNo:∀a b c d:ℝ,a<b→b<c→c<d→d<a+1→phaseAngle a∈A→phaseAngle b∈B→
      phaseAngle c∈A→phaseAngle d∈B→False):
    ∃a b:ℝ,a<t∧t<b∧b≤a+1∧phaseAngle a∈A∧phaseAngle b∈A∧
      (∀s∈Ioo a b,phaseAngle s∉A)∧B⊆phaseAngle ''Icc a b:=by
  obtain ⟨a,b,hat,htb,hLen,ha,hb,hGap⟩:=actual_closed_gap_containing_angle hA hUnitA hNon htA
  refine ⟨a,b,hat,htb,hLen,ha,hb,hGap,?_⟩
  intro z hz
  obtain ⟨w,hw,hW⟩:=actual_angle_in_one_turn (hUnitB hz) a
  have hwB:w≤b:=by
    by_contra! hh
    exact hNo a t b w hat htb hh hw.2 ha htB hb (hW.symm ▸ hz)
  exact ⟨w,⟨hw.1,hwB⟩,hW⟩

lemma actual_periodic_root_gap_length {d:ℕ}(hd:2≤d){A:Set ℂ}
    (hRot:∀t:ℝ,phaseAngle t∈A→phaseAngle (t+1/(d:ℝ))∈A)
    {a b:ℝ}(hab:a<b)(ha:phaseAngle a∈A)
    (hGap:∀s∈Ioo a b,phaseAngle s∉A):
    b-a≤1/(d:ℝ):=by
  have hdp:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  by_contra! h
  exact hGap _ ⟨lt_add_of_pos_right _ (one_div_pos.mpr hdp),by linarith⟩ (hRot a ha)


theorem actual_infinite_unlinked_has_outside {A B:Set ℂ}
    (hB:B.Infinite)(hUnit:B⊆{z:ℂ|‖z‖=1})
    (hNo:∀a b c d:ℝ,a<b→b<c→c<d→d<a+1→phaseAngle a∈A→phaseAngle b∈B→
      phaseAngle c∈A→phaseAngle d∈B→False):
    ∃t:ℝ,phaseAngle t∈B∧phaseAngle t∉A:=by
  by_contra! h
  let S:={t:ℝ|t∈Ico (0:ℝ) 1∧phaseAngle t∈B}
  have hIm:phaseAngle ''S=B:=by
    ext z;constructor
    · rintro ⟨t,ht,rfl⟩;exact ht.2
    · intro hz
      obtain ⟨t,ht,he⟩:=actual_angle_in_one_turn (hUnit hz) 0
      exact ⟨t,⟨by simpa using ht,he.symm ▸ hz⟩,he⟩
  have hS:S.Infinite:=by
    intro hs
    exact hB (hIm ▸ hs.image phaseAngle)
  letI:Infinite S:=infinite_coe_iff.2 hS
  obtain ⟨f,hf|hf⟩:=Infinite.exists_strictMono_or_strictAnti S
  · exact hNo (f 0) (f 1) (f 2) (f 3) (hf (by norm_num)) (hf (by norm_num))
      (hf (by norm_num)) (by linarith[(f 3).2.1.2,(f 0).2.1.1])
      (h _ (f 0).2.2) (f 1).2.2 (h _ (f 2).2.2) (f 3).2.2
  · exact hNo (f 3) (f 2) (f 1) (f 0) (hf (by norm_num)) (hf (by norm_num))
      (hf (by norm_num)) (by linarith[(f 0).2.1.2,(f 3).2.1.1])
      (h _ (f 3).2.2) (f 2).2.2 (h _ (f 1).2.2) (f 0).2.2

end GeneralMultibrot.ActualPrimitiveUnlinkedGapContainment
