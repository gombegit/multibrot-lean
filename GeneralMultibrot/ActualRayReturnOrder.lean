/-
A noncritical actual periodic return preserves the lifted cyclic order
of all incident external rays, through the checked logarithmic local map.
No local-connectivity or finite ray cardinality assumption is made.
-/
module
public import GeneralMultibrot.ActualDynamicalRayOrder

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ArcOrder
open GeneralMultibrot.ActualLandingPhasePeriod

namespace GeneralMultibrot.ActualRayReturnOrder
set_option maxHeartbeats 1500000

def landingAngles (d : ℕ) (hd : 2≤d) (c x : ℂ) : Set ℝ :=
  {θ | Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>] 0) (𝓝 x)}

theorem landingAngles_add_int {d : ℕ} {hd : 2≤d} {c x : ℂ} {θ : ℝ}
    (hθ : θ∈landingAngles d hd c x) (n : ℤ) : θ+n∈landingAngles d hd c x := by
  unfold landingAngles at *
  rw [mem_ofPred_eq,phaseAngle_add_int]
  exact hθ

theorem landingAngles_mul {d p : ℕ} (hd : 2≤d) {c x : ℂ} (hc : c∈multibrotSet d)
    (hfix : orbitPoint d c x p=x) {θ : ℝ} (hθ : θ∈landingAngles d hd c x) :
    (d:ℝ)^p*θ∈landingAngles d hd c x := by
  change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle ((d:ℝ)^p*θ))) (𝓝[>] 0) (𝓝 x)
  have h := image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle θ) p hθ
  rw [hfix] at h
  rw [show (d:ℝ)^p=((d^p:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  exact h

theorem not_below_self (L : ℝ→ℂ) : ¬Below L L := by
  rintro ⟨s,t,hs,ht,he,hi⟩
  rcases lt_trichotomy s t with h|rfl|h
  · exact (not_lt_of_ge he.ge) (ht s h)
  · exact (lt_irrefl _) hi
  · exact (not_lt_of_ge he.le) (hs t h)

theorem pr_iterate {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    (θ s : ℝ) : orbitPoint d c (pr d hd c θ s) p=
      pr d hd c ((d:ℝ)^p*θ) (s+Real.log ((d:ℝ)^p)) := by
  have h := map_iterate_ray hd (globalChart d hd) hc (norm_phaseAngle θ) (Real.exp_pos s) (n:=p)
  change orbitPoint d c (pr d hd c θ s) p=rayPt (fun p=>globalChi d hd p.1 p.2) c
    (phaseAngle θ^(d^p)) ((d:ℝ)^p*Real.exp s) at h
  rw [h,pr,show (d:ℝ)^p=((d^p:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow,Real.exp_add,Real.exp_log (by positivity),mul_comm (Real.exp s)]
  
/-- Actual lifted rotation on the real set of rays landing at a
noncritical return fixed point. It is strictly increasing and commutes
with all integer translates. The congruence to d^pθ is exact. -/
theorem exists_actual_order_lift {d p : ℕ} (hd : 2≤d) {c x : ℂ} (hc : c∈multibrotSet d)
    (hfix : orbitPoint d c x p=x) (hm : cycleMultiplier d c x p≠0) :
    ∃ H : ℝ→ℝ,
      (∀ θ∈landingAngles d hd c x,H θ∈landingAngles d hd c x ∧ ∃ n : ℤ,H θ=(d:ℝ)^p*θ+n) ∧
      StrictMonoOn H (landingAngles d hd c x) ∧
      ∀ θ∈landingAngles d hd c x,∀ n : ℤ,H (θ+n)=H θ+n := by
  classical
  let Θ := landingAngles d hd c x
  let D : ℝ := (d:ℝ)^p
  let F : ℂ→ℂ := fun z=>orbitPoint d c z p
  let t := Real.log D
  have hF : AnalyticAt ℂ F x := AnalyticAt.comp (f:=fun z : ℂ=>(c,z)) (analyticAt_orbitPoint_joint d p (c,x))
    (analyticAt_const.prod analyticAt_id)
  have hFD : HasDerivAt F (cycleMultiplier d c x p) x := hasDerivAt_orbitPoint d c x p
  obtain ⟨R,G,hG⟩ := exists_logForm hF hfix hFD hm
  have hMul (θ : Θ) : D*(θ:ℝ)∈Θ := landingAngles_mul hd hc hfix θ.2
  choose L hL using fun θ : Θ=>exists_lift hd hc θ θ.2
  have hLift (θ : Θ) : ∃ n : ℤ,∀ᶠ s in atBot,
      G (L θ s)=L ⟨D*(θ:ℝ),hMul θ⟩ (s+t)+(2*π*n:ℝ)*I := by
    let LL := L ⟨D*(θ:ℝ),hMul θ⟩
    have hLL : Lift d hd c x (D*(θ:ℝ)) LL := hL ⟨D*(θ:ℝ),hMul θ⟩
    have hLLc : Continuous (fun s=>LL (s+t)) := hLL.log.arc.cont.comp (by fun_prop)
    apply hG.adjust (hL θ).log.arc hLLc
    intro s
    rw [hLL.log.eq,← pr_iterate hd hc (θ:ℝ) s]
    change orbitPoint d c (pr d hd c θ s) p-x=F (x+exp (L θ s))-x
    rw [(hL θ).log.eq]
    congr 2
    ring
  choose k hk using hLift
  let H : ℝ→ℝ := fun θ=>if h:θ∈Θ then D*θ+k ⟨θ,h⟩ else θ
  have hHdef (θ : Θ) : H θ=D*(θ:ℝ)+k θ := by
    unfold H
    rw [dite_eq_left θ.2]
  have hH (θ : Θ) : H θ∈Θ := by
    rw [hHdef θ]
    exact landingAngles_add_int (hMul θ) (k θ)
  let img : Θ→Θ := fun θ=>⟨H θ,hH θ⟩
  have hLadd (θ : Θ) (n : ℤ) :
      L ⟨(θ:ℝ)+n,landingAngles_add_int θ.2 n⟩=fun s=>L θ s+(2*π*n:ℝ)*I := by
    exact ((hL θ).add n).unique (hL ⟨(θ:ℝ)+n,landingAngles_add_int θ.2 n⟩)
  have hLimage (θ : Θ) : ∀ᶠ s in atBot,L (img θ) (s+t)=G (L θ s) := by
    have hEq : L (img θ)=fun s=>L ⟨D*(θ:ℝ),hMul θ⟩ s+(2*π*k θ:ℝ)*I := by
      have h := hLadd ⟨D*(θ:ℝ),hMul θ⟩ (k θ)
      have he : img θ=(⟨D*(θ:ℝ)+k θ,landingAngles_add_int (hMul θ) (k θ)⟩ : Θ) :=
        Subtype.ext (hHdef θ)
      rw [he]
      exact h
    filter_upwards [hk θ] with s hs
    rw [hEq,hs]
  refine ⟨H,fun θ hθ=>⟨hH ⟨θ,hθ⟩,k ⟨θ,hθ⟩,hHdef ⟨θ,hθ⟩⟩,?_,?_⟩
  · intro θ hθ θ' hθ' hlt
    let a : Θ := ⟨θ,hθ⟩
    let b : Θ := ⟨θ',hθ'⟩
    have hA := hL a
    have hB := hL b
    have hIA := (hL (img a)).log.arc.shift t
    have hIB := (hL (img b)).log.arc.shift t
    have hLower := hA.below hd hc hB hlt
    have hDis := hA.dis hd hc hB hlt.ne
    have hMap := Below.map hA.log.arc hB.log.arc hIA hIB hDis hG.near
      (hLimage a) (hLimage b) hLower
    have hB' := below_shift hMap
    by_contra! hwrong
    rcases hwrong.lt_or_eq with hwrong|he
    · have hback := (hL (img b)).below hd hc (hL (img a)) hwrong
      exact (hB'.not (hL (img a)).log.arc (hL (img b)).log.arc
        ((hL (img a)).dis hd hc (hL (img b)) hwrong.ne.symm)) hback
    · have hie : img a=img b := Subtype.ext he.symm
      rw [hie] at hB'
      exact not_below_self _ hB'
  · intro θ hθ n
    let a : Θ := ⟨θ,hθ⟩
    let b : Θ := ⟨θ+n,landingAngles_add_int hθ n⟩
    let e : Θ := ⟨H θ+n,landingAngles_add_int (hH a) n⟩
    have hAB : L b=fun s=>L a s+(2*π*n:ℝ)*I := hLadd a n
    have hIE : L e=fun s=>L (img a) s+(2*π*n:ℝ)*I := hLadd (img a) n
    have heq : ∀ᶠ s in atBot,L (img b) (s+t)=L e (s+t) := by
      filter_upwards [hLimage a,hLimage b] with s hs hs'
      rw [hs',hAB,hIE]
      change G (L a s+(2*π*n:ℝ)*I)=L (img a) (s+t)+(2*π*n:ℝ)*I
      rw [hs,hG.add]
    obtain ⟨s,hs⟩ := heq.exists
    by_contra hne
    exact (hL (img b)).dis hd hc (hL e) hne (s+t) (s+t) hs

end GeneralMultibrot.ActualRayReturnOrder
