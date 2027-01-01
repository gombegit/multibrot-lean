/- Every finite preimage component of a true marked center cap
has exactly one preimage of the marked value on its own branch.
This is proved by induction over actual one-step preimages, separating
critical-value and uncritical full-target cases, without any assumption
that the d^l-fold return is already a power disk. -/
module
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.UnboundedActualCenterWind

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
namespace GeneralMultibrot.UnboundedCenterCapComponent
set_option maxHeartbeats 2200000

lemma centerMarks_step {d:ℕ} {c z:ℂ} (hz:z∈centerMarks d c):
    criticalIter d c z∈centerMarks d c:=by
  obtain ⟨i,hi⟩:=hz
  refine ⟨i+1,?_⟩
  change orbitPoint d c 0 (i+1)=criticalIter d c z
  rw [orbitPoint,iterate_succ_apply']
  exact congrArg (criticalIter d c) hi

lemma centerMarks_iterate {d:ℕ} {c z:ℂ} (hz:z∈centerMarks d c) (m:ℕ):
    (criticalIter d c)^[m] z∈centerMarks d c:=by
  induction m with
  | zero=>exact hz
  | succ m ih=>rw [iterate_succ_apply'];exact centerMarks_step ih

/-- Actual one-step component factorization over a finite polynomial
preimage component. -/
lemma iterate_component_step {d:ℕ} (hd:2≤d) (c:ℂ) {V:Set ℂ}
    (hVo:IsOpen V) {m:ℕ} {a:ℂ} (ha:(criticalIter d c)^[m+1] a∈V):
    connectedComponentIn (((criticalIter d c)^[m+1])⁻¹' V) a =
      connectedComponentIn ((criticalIter d c)⁻¹' connectedComponentIn
        (((criticalIter d c)^[m])⁻¹' V) (criticalIter d c a)) a:=by
  let f:=criticalIter d c
  let U:=connectedComponentIn (f^[m+1] ⁻¹' V) a
  let W:=connectedComponentIn (f^[m] ⁻¹' V) (f a)
  let Z:=connectedComponentIn (f⁻¹' W) a
  have hfa:f^[m] (f a)∈V:=by rw [←iterate_succ_apply];exact ha
  have haU:a∈U:=mem_connectedComponentIn ha
  have hfaW:f a∈W:=mem_connectedComponentIn hfa
  have hc:Continuous f:=by change Continuous (fun z:ℂ=>z^d+c);fun_prop
  have him:IsPreconnected (f '' U):=(isPreconnected_connectedComponentIn: IsPreconnected U).image _ hc.continuousOn
  have hMap:f '' U⊆f^[m] ⁻¹' V:=by
    rintro _ ⟨z,hz,rfl⟩
    change f^[m] (f z)∈V
    rw [←iterate_succ_apply]
    exact (connectedComponentIn_subset (f^[m+1] ⁻¹' V) a hz : z∈f^[m+1] ⁻¹' V)
  have hF: f '' U⊆W:=him.subset_connectedComponentIn (mem_image_of_mem f haU) hMap
  have hUW:U⊆f⁻¹' W:=fun z hz=>hF (mem_image_of_mem f hz)
  have hUZ:U⊆Z:=isPreconnected_connectedComponentIn.subset_connectedComponentIn haU hUW
  have hZU:Z⊆f^[m+1]⁻¹' V:=by
    intro z hz
    change f^[m+1] z∈V
    rw [iterate_succ_apply]
    have hZz:z∈f⁻¹' W:=connectedComponentIn_subset _ _ hz
    have hWz:f z∈W:=hZz
    exact (connectedComponentIn_subset (f^[m] ⁻¹' V) (f a) hWz : f z∈f^[m] ⁻¹' V)
  exact subset_antisymm hUZ (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hfaW) hZU)

/-- The marked fiber is unique in every actual finite preimage component,
even across arbitrarily many returns through the critical phase. -/
theorem marked_component_unique {d:ℕ} (hd:2≤d) {c:ℂ}
    {V:Set ℂ} (hVo:IsOpen V) (hVb:Bornology.IsBounded V) (hVf:IsPreconnected Vᶜ)
    (m:ℕ) {a:ℂ} (haM:a∈centerMarks d c) (ha:(criticalIter d c)^[m] a∈V)
    (hMark:∀ z∈centerMarks d c,z∈V→z=(criticalIter d c)^[m] a):
    let U:=connectedComponentIn (((criticalIter d c)^[m])⁻¹' V) a
    (∀ z∈U,(criticalIter d c)^[m] z=(criticalIter d c)^[m] a→z=a) ∧
      ∀ z∈centerMarks d c,z∈U→z=a:=by
  induction m generalizing a with
  | zero=>
    refine ⟨fun z _ he=>he,fun z hz hU=>?_⟩
    exact hMark z hz (connectedComponentIn_subset _ _ hU)
  | succ m ih=>
    let f:=criticalIter d c
    let b:=f a
    have hbM:b∈centerMarks d c:=centerMarks_step haM
    have hb:f^[m] b∈V:=by dsimp [b];rw [←iterate_succ_apply];exact ha
    have hMark':∀ z∈centerMarks d c,z∈V→z=f^[m] b:=by
      intro z hz hzV;dsimp [b];rw [←iterate_succ_apply];exact hMark z hz hzV
    obtain ⟨hFiber,hSingle⟩:=ih hbM hb hMark'
    let W:=connectedComponentIn (f^[m] ⁻¹' V) b
    let U:=connectedComponentIn (f^[m+1] ⁻¹' V) a
    have hbW:b∈W:=mem_connectedComponentIn hb
    have hUeq:U=connectedComponentIn (f⁻¹' W) a:=iterate_component_step hd c hVo ha
    have hFo:IsOpen W:=(hVo.preimage (return_continuous d c m)).connectedComponentIn
    have hFb:Bornology.IsBounded W:=(iterate_preimage_bounded hd c m hVb).subset (connectedComponentIn_subset _ _)
    have hFf:IsPreconnected Wᶜ:=actual_return_source_full hd hVo hVb hVf
    have hUnique:∀ z∈U,f^[m+1] z=f^[m+1] a→z=a:=by
      intro z hz he
      have hzW:f z∈W:=(connectedComponentIn_subset (f⁻¹' W) a (hUeq ▸ hz) : z∈f⁻¹' W)
      have he':f^[m] (f z)=f^[m] b:=by
        change f^[m] (f z)=f^[m] (f a)
        rw [←iterate_succ_apply,←iterate_succ_apply];exact he
      have hEq:f z=b:=hFiber _ hzW he'
      by_cases hC:c∈W
      · have hcm:c∈centerMarks d c:=⟨1,by simp [orbitPoint,PolynomialCovering.criticalIter_zero (show 0<d by omega)]⟩
        have hcB:c=b:=hSingle _ hcm hC
        have ha0:a=0:=by
          have haC:f a=c:=hcB.symm
          change a^d+c=c at haC
          have hzero:a^d=0:=by linear_combination haC
          by_contra h;exact (pow_ne_zero d h) hzero
        have hz0:z=0:=by
          have hpre:f z=c:=hEq.trans hcB.symm
          have :z^d=0:=by change z^d+c=c at hpre;linear_combination hpre
          by_contra h;exact (pow_ne_zero d h) this
        exact hz0.trans ha0.symm
      · have hBij:=noncritical_component_bijective hd c hFo isPreconnected_connectedComponentIn hFb hFf hC hbW
        apply hBij.injOn (hUeq ▸ hz) (mem_connectedComponentIn hbW)
        exact hEq
    refine ⟨hUnique,?_⟩
    intro z hzM hzU
    have hzm:f^[m+1] z∈centerMarks d c:=centerMarks_iterate hzM _
    have hzV:z∈f^[m+1] ⁻¹' V:=connectedComponentIn_subset (f^[m+1] ⁻¹' V) a hzU
    exact hUnique z hzU (hMark _ hzm hzV)

end GeneralMultibrot.UnboundedCenterCapComponent
