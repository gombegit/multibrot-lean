/- Actual square homotopy lifts through the first return of a
critical-value parabolic component, avoiding its critical value. -/
module

public import GeneralMultibrot.ActualFirstReturnLifting

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CriticalFatouSheet
open GeneralMultibrot.ActualFirstReturnLifting GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.ActualFirstReturnHomotopy
set_option maxHeartbeats 750000

theorem lift_firstReturn_homotopy {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈interior (filledJuliaSet d c)) (hp : 0<p)
    (hper : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin : ∀ j : ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    (H : C(unitInterval×unitInterval,ℂ))
    (hHm : ∀ s t,H (s,t)∈fatouComponent d c c)
    (hAvoid : ∀ s t,H (s,t)≠c)
    {z₀ : ℂ} (hz₀ : z₀∈fatouComponent d c c)
    (hbase : ∀ s,(criticalIter d c)^[p] z₀=H (s,0)) :
    ∃ Q : C(unitInterval×unitInterval,ℂ),
      (∀ s t,Q (s,t)∈fatouComponent d c c) ∧
      (∀ s,Q (s,0)=z₀) ∧
      ∀ s t,(criticalIter d c)^[p] (Q (s,t))=H (s,t) := by
  let U := fatouComponent d c c
  let C₀ := fatouComponent d c 0
  let f := criticalIter d c
  let A := f^[p-1]
  have hEq : f^[p]=f ∘ A := by rw [show p=(p-1).succ by omega,Function.iterate_succ']
  obtain ⟨h0I,hB,G,hG,hGm,hGL,hGR⟩ := criticalValue_firstReturn_prefix hd hc hp hper hmin
  have hpow (s : unitInterval) : (A z₀)^d=H (s,0)-c := by
    have h := hbase s
    change f^[p] z₀=H (s,0) at h
    rw [hEq,Function.comp_apply] at h
    change (A z₀)^d+c=H (s,0) at h
    linear_combination h
  have hAn : A z₀≠0 := by
    intro h
    have h' := hpow 0
    rw [h,zero_pow (show d≠0 by omega)] at h'
    exact hAvoid 0 0 (by linear_combination -h')
  let H' : C(unitInterval×unitInterval,{z : ℂ // z≠0}) :=
    ⟨fun x=>⟨H (x.2,x.1)-c,sub_ne_zero.mpr (hAvoid x.2 x.1)⟩,
      ((H.continuous.comp continuous_swap).sub continuous_const).subtype_mk _⟩
  let r₀ : C(unitInterval,{z : ℂ // z≠0}) := ⟨fun _=>⟨A z₀,hAn⟩,continuous_const⟩
  have hInit (s : unitInterval) : H' (0,s)=puncturedPowerMap d (r₀ s) := Subtype.ext (hpow s).symm
  have cov := puncturedPowerMap_isCovering d (by omega : 0<d)
  let L := cov.liftHomotopy H' r₀ hInit
  let r : C(unitInterval×unitInterval,ℂ) := ⟨fun x=>(L (x.2,x.1)).1,by fun_prop⟩
  have hrpow (s t : unitInterval) : (r (s,t))^d=H (s,t)-c :=
    congrArg Subtype.val (congr_fun (cov.liftHomotopy_lifts H' r₀ hInit) (t,s))
  have hrinit (s : unitInterval) : r (s,0)=A z₀ := congrArg Subtype.val (cov.liftHomotopy_zero H' r₀ hInit s)
  have hrC : ∀ s t,r (s,t)∈C₀ := by
    intro s t
    change r (s,t)∈fatouComponent d c 0
    rw [← preimage_criticalValue_component hd h0I]
    change (r (s,t))^d+c∈fatouComponent d c c
    rw [hrpow,sub_add_cancel]
    exact hHm s t
  let Q : C(unitInterval×unitInterval,ℂ) := ⟨G∘r,
    hG.continuousOn.comp_continuous r.continuous (fun x=>hrC x.1 x.2)⟩
  refine ⟨Q,fun s t=>hGm (hrC s t),fun s=>?_,fun s t=>?_⟩
  · change G (r (s,0))=z₀
    rw [hrinit,hGL hz₀]
  · change f^[p] (G (r (s,t)))=H (s,t)
    rw [hEq,Function.comp_apply,show A (G (r (s,t)))=r (s,t) from hGR (hrC s t)]
    change (r (s,t))^d+c=H (s,t)
    rw [hrpow,sub_add_cancel]

end GeneralMultibrot.ActualFirstReturnHomotopy
