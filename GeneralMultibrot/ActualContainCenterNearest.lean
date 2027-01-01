/- Actual finite center-orbit nearest spacing labels. Shift to the critical-value phase without altering the physical center orbit, and select genuine nearest distinct labeled centers for all finite marks. -/
module
public import GeneralMultibrot.ActualContainInitialLabels
public import GeneralMultibrot.UnboundedCuspTheory
@[expose] public section
noncomputable section
open Set Metric Complex Function
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualContainRadialSteps
set_option maxHeartbeats 1000000

lemma shifted_center_range {d n:ℕ}{c:ℂ}(hC:IsCenter d c n):
    range (fun i:Fin n=>orbitPoint d c (orbitPoint d c 0 1) i.val)=
    range (fun i:Fin n=>orbitPoint d c 0 i.val):=by
  have hn:=hC.1
  ext q
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨⟨(i.val+1)%n,Nat.mod_lt _ hn⟩,?_⟩
    change orbitPoint d c 0 ((i.val+1)%n)=orbitPoint d c (orbitPoint d c 0 1) i.val
    rw [←orbitPoint_mod_period hC.periodic,orbitPoint_add]
  · rintro ⟨i,rfl⟩
    by_cases hi:i.val=0
    · refine ⟨⟨n-1,by omega⟩,?_⟩
      change orbitPoint d c (orbitPoint d c 0 1) (n-1)=orbitPoint d c 0 i.val
      rw [hi,←orbitPoint_add,show n-1+1=n by omega]
      exact hC.periodic.2
    · refine ⟨⟨i.val-1,by have h:=i.isLt;omega⟩,?_⟩
      change orbitPoint d c (orbitPoint d c 0 1) (i.val-1)=orbitPoint d c 0 i.val
      rw [←orbitPoint_add,show i.val-1+1=i.val by omega]

/-- True nearest distinct physical center labels. The radius is
exactly spacing of the entire actual finite center cycle. -/
theorem actual_shifted_center_nearest {d n:ℕ}{c:ℂ}(hC:IsCenter d c n)(hn2:1 < n):
    let w:=fun i:Fin n=>orbitPoint d c (orbitPoint d c 0 1) i.val
    let W:=range (fun i:Fin n=>orbitPoint d c 0 i.val)
    ∃ near:Fin n → Fin n,∀i,near i≠i∧‖w (near i)-w i‖=spacing W (w i):=by
  dsimp only
  let w:Fin n → ℂ:=fun i=>orbitPoint d c (orbitPoint d c 0 1) i.val
  let W:=range w
  have hwEq:W=range (fun i:Fin n=>orbitPoint d c 0 i.val):=shifted_center_range hC
  rw [←hwEq]
  have hP:=exact_periodic_shift hC 1
  have hI:Injective w:=by
    intro i j he
    have h:=Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter d c) (x:=orbitPoint d c 0 1)
    rw [hP.2] at h
    exact Fin.ext (h i.isLt j.isLt he)
  have hW:W.Finite:=finite_range _
  have hNear:∀i:Fin n,∃j:Fin n,j≠i∧‖w j-w i‖=spacing W (w i):=by
    intro i
    have hex:∃j:Fin n,j≠i:=by
      let a:Fin n:=⟨0,by omega⟩
      let b:Fin n:=⟨1,hn2⟩
      have hab:a≠b:=by intro he;have h:=congrArg Fin.val he;norm_num [a,b] at h
      by_cases h:a=i
      · exact ⟨b,fun e=>hab (h.trans e.symm)⟩
      · exact ⟨a,h⟩
    obtain ⟨j,hji⟩:=hex
    have hNon:(W\{w i}).Nonempty:=⟨w j,⟨⟨j,rfl⟩,fun e=>hji (hI e)⟩⟩
    obtain ⟨q,hq,hqdist⟩:=(hW.subset (sdiff_subset (t:={w i}))).isClosed.exists_infDist_eq_dist hNon (w i)
    obtain ⟨j',rfl⟩:=hq.1
    refine ⟨j',fun e=>hq.2 (e ▸ rfl),?_⟩
    rw [spacing,hqdist,dist_eq_norm,norm_sub_rev]
  choose near hnear using hNear
  exact ⟨near,hnear⟩

/-- The inverse mark corresponding to positive iteration i lies by
the actual center of phase i mod n when labels start at phase one. -/
lemma actual_shifted_positive_mark_center {d n:ℕ}{c:ℂ}(hC:IsCenter d c n){i:ℕ}(hi:0 < i):
    orbitPoint d c (orbitPoint d c 0 1) ((i-1)%n)=orbitPoint d c 0 (i%n):=by
  have hP:=exact_periodic_shift hC 1
  rw [←orbitPoint_mod_period hP.periodic,←orbitPoint_add,show i-1+1=i by omega,orbitPoint_mod_period hC.periodic i]

end GeneralMultibrot.ActualContainRadialSteps
