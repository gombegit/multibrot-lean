/- Reconstructed actual filled return completion, preserving a supplied
physical lift. Not kernel rechecked after rollback. -/
module
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
public import GeneralMultibrot.CanonicalActualIteratePhysicalCompletion
public import GeneralMultibrot.ActualProperMarkedCoverHomotopy

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CenterPrimitiveSphereLift (ext_lift cl_seg loc_seg)
open GeneralMultibrot.PullbackTailPersistence
open GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.ActualProperMarkedCoverHomotopy
noncomputable section
namespace GeneralMultibrot.ActualALMarkedReturnCompletion
set_option maxHeartbeats 1500000

theorem actual_marked_return_finite_fibers {d n e:ℕ}(hd:2≤d)(he:0<e){c:ℂ}
    {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (R:MarkedReturn A B ((criticalIter d c)^[n]) e):
    ∀w:B.D,(R.maps.restrict ⁻¹'{w}).Finite:=by
  intro w
  have hFin:{v:ℂ|v∈A.D∧R.G v=w.1}.Finite:=by
    by_cases hw:w.1∈B.C
    · have hCap:∀v∈{v:ℂ|v∈A.D∧R.G v=w.1},v∈A.C:=by
        intro v hv
        by_contra hn
        exact (R.ann ⟨hv.1,hn⟩).2 (hv.2.symm ▸ hw)
      apply Set.Finite.of_injOn (f:=A.Q) (t:={z:ℂ|(criticalIter d c)^[n] z=B.Q w.1})
      · intro v hv
        exact (R.rel v hv.1).symm.trans (congrArg B.Q hv.2)
      · exact A.Qcap.injOn.mono hCap
      · exact finite_actual_iterate_fiber hd c (B.Q w.1) n
    · apply Set.finite_of_ncard_ne_zero
      rw [R.count w.1 ⟨w.2,hw⟩]
      exact he.ne'
  apply Set.Finite.of_finite_image (f:=Subtype.val) _ Subtype.val_injective.injOn
  apply hFin.subset
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v.2,congrArg Subtype.val (mem_singleton_iff.mp hv)⟩

/-- The GIVEN full open lifted physical path extends at both endpoints
on the actual filled disk, even over a critical value. -/
theorem actual_marked_return_complete_given_path {d n e:ℕ}(hd:2≤d)(he:0<e){c:ℂ}
    {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (R:MarkedReturn A B ((criticalIter d c)^[n]) e)
    (ξ:C(I,ℂ))(hξ:∀t,ξ t∈B.D)
    (g:J→A.D)(hgc:Continuous g)
    (hEq:∀t:J,R.G (g t)=ξ ⟨t.1,t.2.1.le,t.2.2.le⟩):
    ∃β:C(I,ℂ),(∀t,β t∈A.D)∧(∀t:I,R.G (β t)=ξ t)∧
      ∀t:J,β ⟨t.1,t.2.1.le,t.2.2.le⟩=(g t:ℂ):=by
  classical
  let ξ':C(I,B.D):=⟨fun t=>⟨ξ t,hξ t⟩,ξ.continuous.subtype_mk _⟩
  let p:Path (ξ' 0) (ξ' 1):=⟨ξ',rfl,rfl⟩
  let b:ℝ→A.D:=fun r=>if hr:r∈Ioo (0:ℝ) 1 then g ⟨r,hr⟩ else g ⟨1/2,by norm_num,by norm_num⟩
  have hb:ContinuousOn b (Ioo (0:ℝ) 1):=by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hgc using 1
    funext t
    change b t.1=g t
    dsimp only[b]
    rw [dif_pos t.2]
  let proj:A.D→B.D:=R.maps.restrict
  have hL:∀r∈Ioo (0:ℝ) 1,proj (b r)=p.extend r:=by
    intro r hr
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    apply Subtype.ext
    have hbr:b r=g ⟨r,hr⟩:=by dsimp only[b];rw[dif_pos hr]
    change R.G (b r:ℂ)=ξ ⟨r,hr.1.le,hr.2.le⟩
    rw [hbr]
    exact hEq ⟨r,hr⟩
  obtain ⟨L,hL₀,hL₁,hL₂⟩:=ext_lift R.proper.continuous R.proper.isClosedMap
    (actual_marked_return_finite_fibers hd he A B R)
    (Ioo_subset_Icc_self:Set.Ioo (0:ℝ) 1⊆Icc 0 1) cl_seg loc_seg
    p.continuous_extend.continuousOn hb hL
  let β:C(I,ℂ):=⟨fun t=>(L t:ℂ),continuous_subtype_val.comp (hL₀.comp_continuous continuous_subtype_val (fun t=>t.2))⟩
  refine ⟨β,fun t=>(L t).2,?_,?_⟩
  · intro t
    have h:=hL₂ (t:ℝ) t.2
    rw [Path.extend_apply _ t.2] at h
    exact congrArg Subtype.val h
  · intro t
    change (L t.1:ℂ)=g t
    rw [hL₁ _ t.2]
    change ((b t.1):ℂ)=g t
    rw [show b t.1=g t from by dsimp only[b];rw[dif_pos t.2]]

end GeneralMultibrot.ActualALMarkedReturnCompletion
