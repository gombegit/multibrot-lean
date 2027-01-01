/-
SPDX-License-Identifier: Apache-2.0
Actual exterior access comparison in the finite regulated hull:
short physical prefixes, radial rays, and proper-homotopy transport.
Adapted from the degree-independent ideas in Kurik's KahnTreeB.lean
Un.near_path, rad_VA, rad_Lf, and Lf.germ, pinned Apache-2.0 reference.
-/
module

public import GeneralMultibrot.PrimitivePhysicalAccess
public import GeneralMultibrot.PolynomialCovering
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology Function Metric Bornology
open GeneralMultibrot.PrimitiveExteriorAccess
open scoped Classical

namespace GeneralMultibrot.PrimitiveAccessExhaustion

noncomputable section
set_option linter.style.haveILetI false

/-- Points in the true exterior sufficiently close to a compact
physical disk C can be joined to that disk by a positive-height
straight logarithmic segment whose entire physical image stays in O.
The common epsilon is obtained from compact separation in a
fundamental strip, not from a prescribed limiting angular direction. -/
theorem near_path {T C O : Set ℂ} {Ψ : ℝ×ℝ→ℂ} (E : ExteriorStrip T Ψ)
    (hC : IsCompact C) (hCT : C⊆T) (hO : IsOpen O) (hCO : C⊆O)
    (honto : ∀ w∉T, ∃ q : ℝ×ℝ,0<q.1 ∧ Ψ q=w) :
    ∃ ε>0, ∀ w∉T, (∃ c∈C,dist w c<ε) →
      ∃ θ x y : ℝ, Ψ (0,θ)∈C ∧ 0<x ∧ Ψ (x,y)=w ∧
        ∀ s∈Icc (0:ℝ) 1, Ψ (s*x,(1-s)*θ+s*y)∈O := by
  obtain ⟨R,hR⟩ := hC.isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := E.top (R+1)
  let Q : Set (ℝ×ℝ) := Icc 0 (max B 0) ×ˢ Icc 0 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let F : ℝ×ℝ→ℂ := fun q=>Ψ (|q.1|,q.2)
  have hF : Continuous F := E.absolute_height_continuous
  let U : Set (ℝ×ℝ) := {q | ∃ a : ℝ×ℝ, a.1=0 ∧ Ψ a∈C ∧
    ∃ r>0, q∈ball a r ∧ ball a r⊆F⁻¹' O}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr (fun q hq=>by
    obtain ⟨a,ha,hac,r,hr,hqr,hball⟩ := hq
    exact mem_of_superset (isOpen_ball.mem_nhds hqr) (fun z hz=>⟨a,ha,hac,r,hr,hz,hball⟩))
  let Bad : Set ℂ := F '' (Q\U)
  have hBad : IsCompact Bad := (hQ.diff hU).image hF
  have hCBad : C⊆Badᶜ := by
    intro w hw hb
    obtain ⟨q,hq,he⟩ := hb
    have hFmem : F q∈C := by rw [he]; exact hw
    have hx : 0≤q.1 := hq.1.1.1
    have hqΨ : Ψ q∈C := by
      change Ψ (|q.1|,q.2)∈C at hFmem
      rwa [abs_of_nonneg hx,Prod.eta] at hFmem
    have hx0 : q.1=0 := by
      by_contra! hn
      exact E.out q.1 q.2 (lt_of_le_of_ne hx (Ne.symm hn)) (hCT hqΨ)
    have hpre : q∈F⁻¹' O := hCO hFmem
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hO.preimage hF) q hpre
    exact hq.2 ⟨q,hx0,hqΨ,r,hr,mem_ball_self hr,hball⟩
  obtain ⟨δ,hδ,hδ'⟩ := hC.exists_thickening_subset_open hBad.isClosed.isOpen_compl hCBad
  refine ⟨min δ 1,lt_min hδ one_pos,fun w hw hnear=>?_⟩
  obtain ⟨c,hc,hcw⟩ := hnear
  have hwNorm : ‖w‖<R+1 := by
    have h := norm_le_norm_add_norm_sub c w
    rw [←dist_eq_norm,dist_comm] at h
    linarith [hR c hc,hcw.trans_le (min_le_right δ 1)]
  obtain ⟨q,hqx,he⟩ := honto w hw
  obtain ⟨n,hn₁,hn₂⟩ := ExteriorStrip.shifted_fundamental 0 q.2
  let z : ℝ×ℝ := (q.1,q.2-(n:ℝ))
  have hzΨ : Ψ z=w := by
    have hp := E.period q.1 (q.2-(n:ℝ)) n
    rw [sub_add_cancel,Prod.eta] at hp
    exact hp.symm.trans he
  have hzx : 0<z.1 := hqx
  have hzB : z.1≤max B 0 := by
    by_contra! ht
    have hgt := hB z.1 z.2 ((le_max_left _ _).trans_lt ht)
    rw [Prod.eta,hzΨ] at hgt
    linarith
  have hzQ : z∈Q := ⟨⟨hzx.le,hzB⟩,⟨by dsimp [z]; linarith,
    by dsimp [z]; push_cast at hn₂; linarith⟩⟩
  have hzF : F z=w := by dsimp [F]; rw [abs_of_nonneg hzx.le,Prod.eta,hzΨ]
  have hwBad : w∉Bad := hδ' (mem_thickening_iff.mpr
    ⟨c,hc,hcw.trans_le (min_le_left δ 1)⟩)
  have hzU : z∈U := by
    by_contra hn
    exact hwBad ⟨z,⟨hzQ,hn⟩,hzF⟩
  obtain ⟨a,ha,hac,r,hr,hzr,hball⟩ := hzU
  refine ⟨a.2,z.1,z.2,?_,hzx,by simpa using hzΨ,?_⟩
  · rw [←ha]; exact hac
  · intro s hs
    have hmix := (convex_ball a r) (mem_ball_self hr) hzr
      (sub_nonneg.mpr hs.2) hs.1 (by ring : 1-s+s=1)
    have he : ((1-s) • a+s • z)=(s*z.1,(1-s)*a.2+s*z.2) := by
      apply Prod.ext <;> simp [ha,smul_eq_mul]
    rw [he] at hmix
    have hmem := hball hmix
    change Ψ (|s*z.1|,(1-s)*a.2+s*z.2)∈O at hmem
    rwa [abs_of_nonneg (mul_nonneg hs.1 hzx.le)] at hmem

/-- Actual half-open vertical rays can be represented on ℝ with
arbitrary outside-interval values; the actual interval path is unchanged. -/
def HalfRay.extendReal {D : Set ℂ} (a : HalfRay D) (t : ℝ) : ℂ :=
  if h : t∈Ico (0:ℝ) 1 then a.path ⟨t,h⟩ else 0

theorem HalfRay.extendReal_eq {D : Set ℂ} (a : HalfRay D) (t : Half) :
    (HalfRay.extendReal a) t.val=a.path t := by
  simp [HalfRay.extendReal,t.property]

theorem HalfRay.extendReal_vertical {D : Set ℂ} (a : HalfRay D) :
    VerticalArc D (HalfRay.extendReal a) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact a.path.continuous.congr (fun t=>((HalfRay.extendReal_eq a) t).symm)
  · exact ((HalfRay.extendReal_eq a) halfZero).symm ▸ a.start
  · intro t ht
    let u : Half := ⟨t,⟨ht.1.le,ht.2⟩⟩
    rw [show (HalfRay.extendReal a) t=a.path u from (HalfRay.extendReal_eq a) u]
    exact a.avoid u ht.1
  · intro R
    obtain ⟨δ,hδ,h⟩ := a.top R
    refine ⟨δ,hδ,fun t ht hNear=>?_⟩
    let u : Half := ⟨t,⟨ht.1.le,ht.2⟩⟩
    rw [show (HalfRay.extendReal a) t=a.path u from (HalfRay.extendReal_eq a) u]
    exact h u hNear

theorem halfRay_ext {D : Set ℂ} {a b : HalfRay D}
    (h : ∀ t, a.path t=b.path t) : a=b := by
  cases a with
  | mk ap ast aa atp =>
    cases b with
    | mk bp bst ba btp =>
      congr 1
      ext t
      exact h t

theorem HalfRay.extendReal_toHalf {D : Set ℂ} (a : HalfRay D) :
    (HalfRay.extendReal_vertical a).toHalf=a := by
  apply halfRay_ext
  intro t
  exact HalfRay.extendReal_eq a t

/-- Two actual vertical rays with identical tails and initial
prefixes in the same physical collar are properly homotopic.
Both are repaired to the very same radial prefix; there is no
assumption of a priori homotopy inside the collar. -/
theorem same_tail_in_collar {C D N : Set ℂ} (A : PhysicalLowerCollar C D N)
    (a b : HalfRay D) (τ : ℝ) (hτ : 0<τ) (hτ' : τ<1)
    (ha : ∀ t : Half,(t:ℝ)≤τ → a.path t∈N)
    (hb : ∀ t : Half,(t:ℝ)≤τ → b.path t∈N)
    (he : ∀ t : Half,τ≤(t:ℝ) → a.path t=b.path t) :
    a.Homotopic b := by
  obtain ⟨a',haa,hEqA⟩ := A.repair_ray_prefix a τ hτ hτ' ha
  obtain ⟨b',hbb,hEqB⟩ := A.repair_ray_prefix b τ hτ hτ' hb
  have h' : a'=b' := by
    apply halfRay_ext
    intro t
    rw [hEqA t,hEqB t]
    by_cases ht : (t:ℝ)≤τ
    · rw [ite_eq_left ht,ite_eq_left ht]
      congr 2
      apply congrArg A.coord.symm
      apply Subtype.ext
      exact he ⟨τ,hτ.le,hτ'⟩ le_rfl
    · rw [ite_eq_right ht,ite_eq_right ht]
      exact he t (le_of_not_ge ht)
  rw [←h'] at hbb
  exact haa.trans hbb.symm

/-- Actual forward prefix repair for a selected iterated lift. A common
small radius is proved from the physical hull chart and collar.
Any genuine lift whose finite initial segment stays within this radius
of its leaf landing and whose tail is already cut-avoiding is
proper-homotopic to a cut-avoiding physical access at that leaf.

The required diameter shrink of such iterate-lift prefixes is a
separate quantitative dynamical obligation, not built into the output. -/
theorem repair_small_prefix_off_hull {T C D N : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (A : PhysicalLowerCollar C D N)
    (hC : IsCompact C) (hCD : C⊆D) (hDT : D⊆T)
    (honto : ∀ w∉T, ∃ q : ℝ×ℝ,0<q.1 ∧ Ψ q=w) :
    ∃ ε>0, ∀ (a : HalfRay D), a.path halfZero∈C →
      ∀ τ : ℝ, (hτ : 0<τ) → (hτ' : τ<1) →
      (∀ t : Half,(t:ℝ)≤τ → dist (a.path t) (a.path halfZero)<ε) →
      (∀ t : Half,τ≤(t:ℝ) → a.path t∉T) →
      ∃ b : HalfRay D, a.Homotopic b ∧ b.path halfZero∈C ∧
        (∀ t : Half,0<(t:ℝ) → b.path t∉T) ∧
        (∀ t : Half,τ≤(t:ℝ) → b.path t=a.path t) := by
  obtain ⟨ε₁,hε₁,hnear⟩ := near_path E hC (hCD.trans hDT)
    A.neighborhood_open A.contains_C honto
  obtain ⟨ε₂,hε₂,hColl⟩ := hC.exists_thickening_subset_open A.neighborhood_open A.contains_C
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,fun a ha τ hτ hτ' hSmall hTail=>?_⟩
  let τ₀ : Half := ⟨τ,hτ.le,hτ'⟩
  obtain ⟨θ,x,y,hθ,hx,hxy,hs⟩ := hnear (a.path τ₀) (hTail τ₀ le_rfl)
    ⟨a.path halfZero,ha,(hSmall τ₀ le_rfl).trans_le (min_le_left _ _)⟩
  let q : unitInterval→ℂ := fun s=>Ψ ((s:ℝ)*x,(1-(s:ℝ))*θ+(s:ℝ)*y)
  have hq : Continuous q := E.cont.comp_continuous
    ((continuous_subtype_val.mul continuous_const).prodMk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)))
    (fun s=>⟨mul_nonneg (unitInterval.nonneg s) hx.le,mem_univ _⟩)
  have hq₀ : q 0∈C := by simpa [q] using hθ
  have hq₁ : q 1=a.path τ₀ := by simpa [q] using hxy
  have hqoff (s : unitInterval) (hs : 0<(s:ℝ)) : q s∉T :=
    E.out _ _ (mul_pos hs hx)
  let F : Half→ℂ := fun t=>if (t:ℝ)≤τ then q (scaleUp τ hτ t) else a.path t
  have hF : Continuous F := by
    apply Continuous.if_le (hq.comp (continuous_scaleUp τ hτ)) a.path.continuous
      continuous_subtype_val continuous_const
    intro t ht
    change q (scaleUp τ hτ t)=a.path t
    rw [scaleUp_at_join τ hτ t ht,hq₁]
    exact congrArg a.path (Subtype.ext ht.symm)
  have hleft (t : Half) (ht : (t:ℝ)≤τ) : F t=q (scaleUp τ hτ t) := by
    dsimp [F]; rw [ite_eq_left ht]
  have hright (t : Half) (ht : τ≤(t:ℝ)) : F t=a.path t := by
    by_cases he : (t:ℝ)=τ
    · rw [hleft t he.le,scaleUp_at_join τ hτ t he,hq₁]
      exact congrArg a.path (Subtype.ext he.symm)
    · dsimp [F]; rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne ht (Ne.symm he)))]
  have hStart : F halfZero∈C := by
    rw [hleft halfZero hτ.le,show scaleUp τ hτ halfZero=0 from
      Subtype.ext (by simp [scaleUp,halfZero])]
    exact hq₀
  have hOff (t : Half) (ht : 0<(t:ℝ)) : F t∉T := by
    by_cases h : (t:ℝ)≤τ
    · rw [hleft t h]
      exact hqoff _ (lt_min (div_pos ht hτ) one_pos)
    · rw [hright t (le_of_not_ge h)]
      exact hTail t (le_of_not_ge h)
  have htop (R : ℝ) : ∃ δ>0, ∀ t : Half,1-(t:ℝ)<δ → R<‖F t‖ := by
    obtain ⟨δ,hδ,h⟩ := a.top R
    refine ⟨min δ (1-τ),lt_min hδ (by linarith),fun t ht=>?_⟩
    have hτt : τ≤(t:ℝ) := by linarith [ht.trans_le (min_le_right _ _)]
    rw [hright t hτt]
    exact h t (ht.trans_le (min_le_left _ _))
  let b : HalfRay D := ⟨⟨F,hF⟩,hCD hStart,fun t ht hd=>hOff t ht (hDT hd),htop⟩
  have haPref : ∀ t : Half,(t:ℝ)≤τ→a.path t∈N := by
    -- At zero, use actual continuity and compactness of the collar.
    have hposMem : ∀ t∈Ioo (0:ℝ) 1,t≤τ→(HalfRay.extendReal a) t∈N := by
      intro t ht hτt
      let u : Half := ⟨t,⟨ht.1.le,ht.2⟩⟩
      rw [show (HalfRay.extendReal a) t=a.path u from (HalfRay.extendReal_eq a) u]
      exact A.exterior_in_collar ⟨hColl (mem_thickening_iff.mpr
        ⟨a.path halfZero,ha,(hSmall u hτt).trans_le (min_le_right _ _)⟩),a.avoid u ht.1⟩
    have h := A.prefix_mem_collar (HalfRay.extendReal_vertical a) τ hτ hτ' hposMem
    rwa [HalfRay.extendReal_toHalf] at h
  have hbPref : ∀ t : Half,(t:ℝ)≤τ→b.path t∈N := by
    have hposMem : ∀ t∈Ioo (0:ℝ) 1,t≤τ→(HalfRay.extendReal b) t∈N := by
      intro t ht hτt
      let u : Half := ⟨t,⟨ht.1.le,ht.2⟩⟩
      rw [show (HalfRay.extendReal b) t=b.path u from (HalfRay.extendReal_eq b) u]
      change F u∈N
      exact A.exterior_in_collar ⟨by rw [hleft u hτt]; exact hs _ (scaleUp τ hτ u).property,
        fun h=>hOff u ht.1 (hDT h)⟩
    have h := A.prefix_mem_collar (HalfRay.extendReal_vertical b) τ hτ hτ' hposMem
    rwa [HalfRay.extendReal_toHalf] at h
  exact ⟨b,same_tail_in_collar A a b τ hτ hτ' haPref hbPref
      (fun t ht=>(hright t ht).symm),hStart,hOff,hright⟩

/-! ## Actual radial representatives and shared-germ homotopy -/

def radialHeight (t : ℝ) : ℝ := t/(1-t)
def radialAccess (Ψ : ℝ×ℝ→ℂ) (θ : ℝ) (t : ℝ) : ℂ := Ψ (radialHeight t,θ)

theorem radialHeight_cont : ContinuousOn radialHeight (Ico 0 1) :=
  continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    (fun t ht=>(sub_pos.mpr ht.2).ne')

theorem radialHeight_pos {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : 0<radialHeight t :=
  div_pos ht.1 (sub_pos.mpr ht.2)

theorem radialHeight_upper (R : ℝ) :
    ∃ δ>0, ∀ t∈Ioo (0:ℝ) 1, 1-t<δ → R<radialHeight t := by
  refine ⟨1/(|R|+2),by positivity,fun t ht hδ=>?_⟩
  have hpos : 0<1-t := sub_pos.mpr ht.2
  rw [lt_div_iff₀ (by positivity)] at hδ
  unfold radialHeight
  rw [lt_div_iff₀ hpos]
  nlinarith [le_abs_self R,abs_nonneg R]

theorem radialHeight_lower : Tendsto radialHeight (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt radialHeight 0 :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  simpa [radialHeight] using hc.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem radial_vertical {T D : Set ℂ} {Ψ : ℝ×ℝ→ℂ} (E : ExteriorStrip T Ψ)
    (hDT : D⊆T) {θ : ℝ} (h : Ψ (0,θ)∈D) :
    VerticalArc D (radialAccess Ψ θ) := by
  refine ⟨E.cont.comp (radialHeight_cont.prodMk continuousOn_const)
    (fun t ht=>⟨div_nonneg ht.1 (sub_nonneg.mpr ht.2.le),mem_univ _⟩),
    by simpa [radialAccess,radialHeight] using h,?_,?_⟩
  · intro t ht hd
    exact E.out _ _ (radialHeight_pos ht) (hDT hd)
  · intro R
    obtain ⟨B,hB⟩ := E.top R
    obtain ⟨δ,hδ,h⟩ := radialHeight_upper B
    exact ⟨δ,hδ,fun t ht hnear=>hB _ _ (h t ht hnear)⟩

theorem radial_off_hull {T : Set ℂ} {Ψ : ℝ×ℝ→ℂ} (E : ExteriorStrip T Ψ)
    (θ : ℝ) : ∀ t∈Ioo (0:ℝ) 1, radialAccess Ψ θ t∉T :=
  fun t ht=>E.out _ _ (radialHeight_pos ht)

theorem radial_lifted {C : Set ℂ} {Ψ : ℝ×ℝ→ℂ} {θ : ℝ}
    (h : θ∈boundaryAngles Ψ C) :
    LiftedAccess Ψ C (radialAccess Ψ θ) radialHeight (fun _=>θ) θ :=
  ⟨radialHeight_cont.mono Ioo_subset_Ico_self,continuousOn_const,
    fun _=>radialHeight_pos,fun _ _=>rfl,radialHeight_lower,radialHeight_upper,h,
    fun _ _=>⟨fun h=>Eventually.of_forall fun _=>h,fun h=>Eventually.of_forall fun _=>h⟩⟩

/-- Every actual cut-avoiding vertical access has an actual radial
representative in the same proper-homotopy class. -/
theorem actual_access_to_radial {T C D N : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (A : PhysicalLowerCollar C D N)
    (hC : IsClosed C) (hCD : C⊆D) (hDT : D⊆T)
    (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    (honto : ∀ z∉T, ∃ q : ℝ×ℝ,0<q.1∧Ψ q=z)
    (hCover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨Ψ q.val,E.out _ _ q.property⟩ : ↥(Tᶜ))))
    {γ : ℝ→ℂ} (g : VerticalArc D γ) (hg : γ 0∈C)
    (ha : ∀ t∈Ioo (0:ℝ) 1, γ t∉T) :
    ∃ θ, ∃ hθ : Ψ (0,θ)∈C,
      g.toHalf.Homotopic (radial_vertical E hDT (hCD hθ)).toHalf := by
  obtain ⟨x,y,θ,hstart,h⟩ := E.lift_actual_access_to_component g hg (hCD.trans hDT) ha hne honto hCover
  refine ⟨θ,h.landing,?_⟩
  obtain ⟨K,hK,h₀,h₁⟩ := exterior_same_component_open_homotopy E hC hCD hDT hne h
    (radial_lifted h.landing)
  exact A.close_open_exterior_homotopy hK g (radial_vertical E hDT (hCD h.landing)) h₀ h₁

/-- A continuous integer-valued real function on a preconnected set
is constant. The proof uses intermediate values, not any postulated
lifting uniqueness at a non-landing angular endpoint. -/
theorem integer_continuous_constant {X : Type*} [TopologicalSpace X]
    {S : Set X} {f : X→ℝ} (hS : IsPreconnected S) (hf : ContinuousOn f S)
    (hInt : ∀ t∈S, ∃ n : ℤ,f t=n) {u v : X} (hu : u∈S) (hv : v∈S) :
    f u=f v := by
  have hP := (hS.image _ hf).ordConnected
  have huv (u v : X) (hu : u∈S) (hv : v∈S) (hlt : f u<f v) : False := by
    obtain ⟨m,hm⟩ := hInt u hu
    obtain ⟨n,hn⟩ := hInt v hv
    have hmn : m<n := by exact_mod_cast (hm ▸ (hn ▸ hlt))
    have hmn' : m+1≤n := by omega
    have hmn'' : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast hmn'
    have hMid : (m:ℝ)+1/2∈Icc (f u) (f v) :=
      ⟨by rw [hm]; linarith,by rw [hn]; linarith⟩
    obtain ⟨t,ht,ht'⟩ := hP.out (mem_image_of_mem f hu) (mem_image_of_mem f hv) hMid
    obtain ⟨k,hk⟩ := hInt t ht
    rw [hk] at ht'
    have hmk : m<k := by exact_mod_cast (by linarith : (m:ℝ)<(k:ℝ))
    have hkm : k<m+1 := by exact_mod_cast (by linarith : (k:ℝ)<(m:ℝ)+1)
    omega
  exact le_antisymm (not_lt.mp (huv v u hv hu)) (not_lt.mp (huv u v hu hv))

/-- The same physical initial germ at a leaf determines the same
proper-homotopy class, even if neither logarithmic angular lift has
a pointwise lower limit. Actual exact exterior fibers force the
integer shift between the two lifted germs to be constant. -/
theorem actual_shared_germ_homotopic {T C D N : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (A : PhysicalLowerCollar C D N)
    (hC : IsClosed C) (hCD : C⊆D) (hDT : D⊆T)
    (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    (honto : ∀ z∉T, ∃ q : ℝ×ℝ,0<q.1∧Ψ q=z)
    (hCover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨Ψ q.val,E.out _ _ q.property⟩ : ↥(Tᶜ))))
    (hFib : ∀ θ θ' t t' : ℝ, 0<t → 0<t' →
      (Ψ (t,θ)=Ψ (t',θ') ↔ t=t' ∧ ∃ n : ℤ,θ'=θ+n))
    {γ γ' : ℝ→ℂ} (g : VerticalArc D γ) (g' : VerticalArc D γ')
    (h₀ : γ 0∈C) (h₁ : γ' 0∈C)
    (ha : ∀ t∈Ioo (0:ℝ) 1,γ t∉T) (ha' : ∀ t∈Ioo (0:ℝ) 1,γ' t∉T)
    {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1) (hgerm : EqOn γ γ' (Ioo 0 τ)) :
    g.toHalf.Homotopic g'.toHalf := by
  obtain ⟨x,y,θ,_,h⟩ := E.lift_actual_access_to_component g h₀ (hCD.trans hDT) ha hne honto hCover
  obtain ⟨x',y',θ',_,h'⟩ := E.lift_actual_access_to_component g' h₁ (hCD.trans hDT) ha' hne honto hCover
  let Δ (t : ℝ) := y' t-y t
  have hsub : Ioo (0:ℝ) τ⊆Ioo 0 1 := Ioo_subset_Ioo_right hτ'.le
  have hΔ : ContinuousOn Δ (Ioo 0 τ) := (h'.y_cont.mono hsub).sub (h.y_cont.mono hsub)
  have hInt : ∀ t∈Ioo 0 τ,∃ n : ℤ,Δ t=n := by
    intro t ht
    have he : Ψ (x t,y t)=Ψ (x' t,y' t) := by
      rw [h.eq t (hsub ht),h'.eq t (hsub ht),hgerm ht]
    obtain ⟨_,n,hn⟩ := (hFib _ _ _ _ (h.pos t (hsub ht)) (h'.pos t (hsub ht))).mp he
    exact ⟨n,by dsimp [Δ]; linarith⟩
  have hmid : τ/2∈Ioo (0:ℝ) τ := ⟨half_pos hτ,by linarith⟩
  obtain ⟨n,hn⟩ := hInt (τ/2) hmid
  have hconst (t : ℝ) (ht : t∈Ioo (0:ℝ) τ) : Δ t=n :=
    (integer_continuous_constant isPreconnected_Ioo hΔ hInt ht hmid).trans hn
  have hshift := h'.shift E (-n)
  have hL : LiftedAccess Ψ C γ' x' (fun t=>y' t+((-n:ℤ):ℝ)) θ := by
    refine ⟨hshift.x_cont,hshift.y_cont,hshift.pos,hshift.eq,hshift.lower,hshift.upper,h.landing,?_⟩
    have he : ∀ᶠ t in 𝓝[>] (0:ℝ), y' t+((-n:ℤ):ℝ)=y t := by
      filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
      have hc := hconst t ht
      dsimp [Δ] at hc
      push_cast
      linarith
    intro β hβ
    constructor
    · intro hβ'
      filter_upwards [(h.sided β hβ).1 hβ',he] with t ht heq
      rwa [heq]
    · intro hβ'
      filter_upwards [(h.sided β hβ).2 hβ',he] with t ht heq
      rwa [heq]
  obtain ⟨K,hK,hK₀,hK₁⟩ := exterior_same_component_open_homotopy E hC hCD hDT hne h hL
  exact A.close_open_exterior_homotopy hK g g' hK₀ hK₁

/-! ## Genuine iterate lifts and the backward starting germ -/

/-- Actual half-open ray lift through a covering, including its initial
point. Proper escape follows from continuity of the ambient map on
compact balls; no assumed lift or escape property of a lift. -/
theorem lift_halfRay {D U : Set ℂ} {F : ℂ→ℂ}
    (hF : Continuous F) (hMap : MapsTo F D D)
    (hCover : IsCoveringMap (U.restrictPreimage F))
    (a : HalfRay D) (hU : ∀ t : Half,a.path t∈U)
    {z : ℂ} (hz : z∈D) (hStart : F z=a.path halfZero) :
    ∃ b : HalfRay D, b.path halfZero=z ∧
      ∀ t : Half, F (b.path t)=a.path t := by
  letI : ContractibleSpace Half := (convex_Ico (𝕜:=ℝ) (0:ℝ) 1).contractibleSpace
    ⟨0,le_rfl,zero_lt_one⟩
  letI : LocallyPathConnectedSpace Half := (convex_Ico (𝕜:=ℝ) (0:ℝ) 1).locallyPathConnectedSpace
  let g : C(Half,U) := ⟨fun t=>⟨a.path t,hU t⟩,a.path.continuous.subtype_mk _⟩
  let z₀ : F⁻¹' U := ⟨z,show F z∈U from by rw [hStart]; exact hU halfZero⟩
  obtain ⟨L,⟨hL₀,hL⟩,-⟩ := hCover.existsUnique_continuousMap_lifts g halfZero z₀
    (Subtype.ext hStart)
  let bpath : C(Half,ℂ) := ⟨fun t=>(L t:ℂ),continuous_subtype_val.comp L.continuous⟩
  have h₀ : bpath halfZero=z := congrArg Subtype.val hL₀
  have hLift : ∀ t : Half,F (bpath t)=a.path t :=
    fun t=>congrArg Subtype.val (congrFun hL t)
  have hAvoid : ∀ t : Half,0<(t:ℝ)→bpath t∉D := fun t ht hn=>
    a.avoid t ht (hLift t ▸ hMap hn)
  have hTop (R : ℝ) : ∃ δ>0, ∀ t : Half,1-(t:ℝ)<δ → R<‖bpath t‖ := by
    have hB : IsCompact (F '' closedBall (0:ℂ) (max R 0)) :=
      (isCompact_closedBall _ _).image hF
    obtain ⟨B,hB⟩ := hB.isBounded.exists_norm_le
    obtain ⟨δ,hδ,hTopA⟩ := a.top B
    refine ⟨δ,hδ,fun t ht=>?_⟩
    by_contra! hbad
    have hmem : F (bpath t)∈F '' closedBall (0:ℂ) (max R 0) :=
      ⟨bpath t,mem_closedBall_zero_iff.mpr (hbad.trans (le_max_left _ _)),rfl⟩
    exact not_lt_of_ge (hB _ hmem) ((hLift t).symm ▸ hTopA t ht)
  exact ⟨⟨bpath,h₀.symm ▸ hz,hAvoid,hTop⟩,h₀,hLift⟩

/-- Specialization to the actual unicritical polynomial iterate;
the exact critical-value set and covering theorem are already proved
for every integer d≥2 in PolynomialCovering. -/
theorem lift_actual_polynomial_iterate_halfRay {d n : ℕ} (hd : 2≤d) (c : ℂ)
    {D : Set ℂ} (hMap : MapsTo (GeneralMultibrot.criticalIter d c) D D)
    (a : HalfRay D)
    (hU : ∀ t : Half,a.path t∉GeneralMultibrot.PolynomialCovering.criticalValueSet d c n)
    {z : ℂ} (hz : z∈D) (hStart : ((GeneralMultibrot.criticalIter d c)^[n]) z=a.path halfZero) :
    ∃ b : HalfRay D,b.path halfZero=z ∧
      ∀ t : Half,((GeneralMultibrot.criticalIter d c)^[n]) (b.path t)=a.path t := by
  have hc : Continuous (GeneralMultibrot.criticalIter d c) := by
    unfold GeneralMultibrot.criticalIter
    fun_prop
  exact lift_halfRay (hc.iterate n) (hMap.iterate n)
    (GeneralMultibrot.PolynomialCovering.iterate_isCoveringMapOn hd c n).isCoveringMap_restrictPreimage
      a hU hz hStart

/-- Two genuine lifts of the same physical initial segment starting at
one point coincide along the segment. The proof uses actual covering
uniqueness on the compact connected half-interval. -/
theorem lift_initial_segment_unique {D U : Set ℂ} {F : ℂ→ℂ}
    (hCover : IsCoveringMap (U.restrictPreimage F))
    (a b : HalfRay D) (τ : ℝ) (hτ : 0<τ) (hτ' : τ<1)
    (ha : ∀ t : Half,(t:ℝ)≤τ → F (a.path t)∈U)
    (hb : ∀ t : Half,(t:ℝ)≤τ → F (b.path t)∈U)
    (he : ∀ t : Half,(t:ℝ)≤τ → F (a.path t)=F (b.path t))
    (h₀ : a.path halfZero=b.path halfZero) :
    ∀ t : Half,(t:ℝ)≤τ → a.path t=b.path t := by
  letI : PreconnectedSpace unitInterval := unitInterval.instConnectedSpaceElemReal.toPreconnectedSpace
  let f₁ : unitInterval→(F⁻¹' U) := fun s=>
    ⟨a.path (scaleDown τ hτ hτ' s),ha _ (mul_le_of_le_one_right hτ.le (unitInterval.le_one s))⟩
  let f₂ : unitInterval→(F⁻¹' U) := fun s=>
    ⟨b.path (scaleDown τ hτ hτ' s),hb _ (mul_le_of_le_one_right hτ.le (unitInterval.le_one s))⟩
  have hf₁ : Continuous f₁ :=
    (a.path.continuous.comp (continuous_scaleDown τ hτ hτ')).subtype_mk _
  have hf₂ : Continuous f₂ :=
    (b.path.continuous.comp (continuous_scaleDown τ hτ hτ')).subtype_mk _
  have heq : (U.restrictPreimage F)∘f₁=(U.restrictPreimage F)∘f₂ := by
    funext s
    apply Subtype.ext
    exact he _ (mul_le_of_le_one_right hτ.le (unitInterval.le_one s))
  have hz : scaleDown τ hτ hτ' 0=halfZero := Subtype.ext (by simp [scaleDown,halfZero])
  have heq₀ : f₁ 0=f₂ 0 := Subtype.ext (by change a.path (scaleDown τ hτ hτ' 0)=b.path (scaleDown τ hτ hτ' 0); rw [hz,h₀])
  have h := hCover.eq_of_comp_eq hf₁ hf₂ heq 0 heq₀
  intro t ht
  have hs := congrArg Subtype.val (congrFun h (scaleUp τ hτ t))
  change a.path (scaleDown τ hτ hτ' (scaleUp τ hτ t))=
    b.path (scaleDown τ hτ hτ' (scaleUp τ hτ t)) at hs
  rwa [scaleDown_scaleUp τ hτ hτ' t ht] at hs

/-- A radial landing outside the closed set of unwanted inverse-hull
contacts has a genuine initial image segment avoiding T. -/
theorem safe_radial_initial_image {T C : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (hCT : C⊆T) {F : ℂ→ℂ} {θ : ℝ}
    (hθ : Ψ (0,θ)∈C) (hsafe : Ψ (0,θ)∉closure (F⁻¹' T\C)) :
    ∃ τ>0, τ<1 ∧ ∀ t∈Ioc (0:ℝ) τ,F (radialAccess Ψ θ t)∉T := by
  have hr := radial_vertical E hCT hθ
  have htend : Tendsto (radialAccess Ψ θ) (𝓝[>] (0:ℝ)) (𝓝 (Ψ (0,θ))) := by
    simpa [radialAccess,radialHeight] using hr.start_tendsto
  obtain ⟨δ,hδ,hOff⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (htend.eventually (isClosed_closure.isOpen_compl.mem_nhds hsafe))
  let τ := min (δ/2) (1/2)
  have hτ : 0<τ := lt_min (half_pos hδ) (by norm_num)
  have hτ₁ : τ<1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨τ,hτ,hτ₁,fun t ht hF=>?_⟩
  have hδpos : 0<δ := hδ
  have htδ : t<δ := by
    have htle : t≤δ/2 := ht.2.trans (min_le_left _ _)
    linarith
  have hn : radialAccess Ψ θ t∉C := fun hc=>
    radial_off_hull E θ t ⟨ht.1,ht.2.trans_lt hτ₁⟩ (hCT hc)
  exact hOff ⟨ht.1,htδ⟩ (subset_closure ⟨hF,hn⟩)

/-- Extend a safe actual image germ to a cut-avoiding proper ray,
keeping the entire genuine initial image segment. The rest is an
explicit radial tail of the actual exterior chart. -/
theorem extend_image_prefix {T C D : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (hCD : C⊆D) (hDT : D⊆T) (F : ℂ→ℂ)
    (hF : Continuous F) (honto : ∀ w∉T,∃ q : ℝ×ℝ,0<q.1∧Ψ q=w)
    (a : HalfRay D) (hStart : F (a.path halfZero)∈C)
    (τ : ℝ) (hτ : 0<τ) (hτ' : τ<1)
    (hSafe : ∀ t : Half,0<(t:ℝ)→(t:ℝ)≤τ→F (a.path t)∉T) :
    ∃ b : HalfRay D,b.path halfZero=F (a.path halfZero) ∧
      (∀ t : Half,0<(t:ℝ)→b.path t∉T) ∧
      (∀ t : Half,(t:ℝ)≤τ→b.path t=F (a.path t)) := by
  let τ₀ : Half := ⟨τ,hτ.le,hτ'⟩
  obtain ⟨q,hq,heq⟩ := honto (F (a.path τ₀)) (hSafe τ₀ hτ le_rfl)
  let x (t : Half) := q.1+max 0 ((t:ℝ)-τ)/(1-(t:ℝ))
  have hx (t : Half) : 0<x t := by
    dsimp [x]
    exact add_pos_of_pos_of_nonneg hq
      (div_nonneg (le_max_left _ _) (sub_pos.mpr t.property.2).le)
  have hxc : Continuous x := continuous_const.add
    ((continuous_const.max (continuous_subtype_val.sub continuous_const)).div
      (continuous_const.sub continuous_subtype_val)
      (fun t=>(sub_pos.mpr t.property.2).ne'))
  let R (t : Half) := Ψ (x t,q.2)
  have hR : Continuous R := E.cont.comp_continuous
    (hxc.prodMk continuous_const) (fun t=>⟨(hx t).le,mem_univ _⟩)
  have hRoff (t : Half) : R t∉T := E.out _ _ (hx t)
  have hjoin (t : Half) (ht : (t:ℝ)=τ) : R t=F (a.path t) := by
    dsimp [R,x]
    rw [ht,sub_self,max_self,zero_div,add_zero,Prod.eta,heq]
    exact congrArg (fun z=>F (a.path z)) (Subtype.ext ht.symm)
  let P (t : Half) := if (t:ℝ)≤τ then F (a.path t) else R t
  have hP : Continuous P := Continuous.if_le (hF.comp a.path.continuous) hR
    continuous_subtype_val continuous_const (fun t ht=>(hjoin t ht).symm)
  have hleft (t : Half) (ht : (t:ℝ)≤τ) : P t=F (a.path t) := by
    dsimp [P]; rw [ite_eq_left ht]
  have hright (t : Half) (ht : τ<(t:ℝ)) : P t=R t := by
    dsimp [P]; rw [ite_eq_right (not_le.mpr ht)]
  have hP₀ : P halfZero=F (a.path halfZero) := hleft halfZero hτ.le
  have hPoff (t : Half) (ht : 0<(t:ℝ)) : P t∉T := by
    by_cases h : (t:ℝ)≤τ
    · rw [hleft t h]; exact hSafe t ht h
    · rw [hright t (lt_of_not_ge h)]; exact hRoff t
  have hPtop (B : ℝ) : ∃ δ>0, ∀ t : Half,1-(t:ℝ)<δ→B<‖P t‖ := by
    obtain ⟨M,hM⟩ := E.top B
    obtain ⟨δ,hδ,hTop⟩ := radialHeight_upper ((|M|+1)/(1-τ)+1)
    refine ⟨min δ ((1-τ)/2),lt_min hδ (by linarith),fun t ht=>?_⟩
    have htτ : τ<(t:ℝ) := by linarith [ht.trans_le (min_le_right _ _)]
    rw [hright t htτ]
    apply hM
    have hLarge := hTop t ⟨hτ.trans htτ,t.property.2⟩ (ht.trans_le (min_le_left _ _))
    have hτpos : 0<1-τ := sub_pos.mpr hτ'
    have hslope : (1-τ)*((|M|+1)/(1-τ)+1)<(1-τ)*radialHeight t :=
      mul_lt_mul_of_pos_left hLarge hτpos
    rw [mul_add,mul_div_cancel₀ _ hτpos.ne'] at hslope
    have he : ((t:ℝ)-τ)/(1-(t:ℝ))=(1-τ)*radialHeight t-τ := by
      unfold radialHeight
      field_simp [(sub_pos.mpr t.property.2).ne']
      ring
    change M<q.1+max 0 ((t:ℝ)-τ)/(1-(t:ℝ))
    rw [max_eq_right (sub_nonneg.mpr htτ.le),he]
    linarith [le_abs_self M]
  exact ⟨⟨⟨P,hP⟩,hCD (show P halfZero∈C from by rw [hP₀]; exact hStart),
    fun t ht hd=>hPoff t ht (hDT hd),hPtop⟩,hP₀,hPoff,hleft⟩

/-- The actual backward access step. If a safe radial representative
of the chosen angular component is supplied, with initial image landing
in the target leaf, then an actual cut-avoiding leaf ray has an actual
lift properly homotopic to the input access. No assumption about
homotopy of the constructed lift is made. The remaining combinatorial
obligation is finding the safe angle outside the finite unwanted
inverse-hull contacts. -/
theorem backward_access_from_safe_angle {T C L D N U : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (A : PhysicalLowerCollar C D N)
    (hC : IsClosed C) (hCD : C⊆D) (hLD : L⊆D) (hDT : D⊆T)
    (hne : ∃ θ, θ∉boundaryAngles Ψ C)
    (honto : ∀ z∉T,∃ q : ℝ×ℝ,0<q.1∧Ψ q=z)
    (hCover : IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1} =>
      (⟨Ψ q.val,E.out _ _ q.property⟩ : ↥(Tᶜ))))
    (hFib : ∀ θ θ' t t' : ℝ,0<t→0<t'→
      (Ψ (t,θ)=Ψ (t',θ') ↔ t=t'∧∃ n : ℤ,θ'=θ+n))
    {F : ℂ→ℂ} (hF : Continuous F) (hFD : MapsTo F D D) (hFT : MapsTo F T T)
    (hMapCover : IsCoveringMap (U.restrictPreimage F)) (hBad : Uᶜ⊆D)
    {γ : ℝ→ℂ} (g : VerticalArc D γ)
    {x y : ℝ→ℝ} {θ₀ θ : ℝ} (h : LiftedAccess Ψ C γ x y θ₀)
    (hAlign : uIcc θ₀ θ⊆boundaryAngles Ψ C)
    (hSafe : Ψ (0,θ)∉closure (F⁻¹' T\C))
    (hLeaf : F (Ψ (0,θ))∈L) (hLeafU : F (Ψ (0,θ))∈U) :
    ∃ base lifted : HalfRay D, base.path halfZero∈L ∧
      (∀ t : Half,0<(t:ℝ)→base.path t∉T) ∧
      (∀ t : Half,F (lifted.path t)=base.path t) ∧
      g.toHalf.Homotopic lifted := by
  have hθ : θ∈boundaryAngles Ψ C := hAlign right_mem_uIcc
  let r := radial_vertical E hDT (hCD hθ)
  have hRad₀ : r.toHalf.path halfZero=Ψ (0,θ) := by
    change radialAccess Ψ θ 0=_
    simp [radialAccess,radialHeight]
  obtain ⟨τ,hτ,hτ',hτSafe⟩ := safe_radial_initial_image E (hCD.trans hDT) hθ hSafe
  have hSafeHalf : ∀ t : Half,0<(t:ℝ)→(t:ℝ)≤τ→F (r.toHalf.path t)∉T :=
    fun t ht hτt=>hτSafe t ⟨ht,hτt⟩
  obtain ⟨base,hb₀,hboff,hbEq⟩ := extend_image_prefix E hLD hDT F hF honto
    r.toHalf (hRad₀.symm ▸ hLeaf) τ hτ hτ' hSafeHalf
  have hbU (t : Half) : base.path t∈U := by
    rcases t.property.1.eq_or_lt with hz|hp
    · have heq : t=halfZero := Subtype.ext hz.symm
      rw [heq,hb₀,hRad₀]
      exact hLeafU
    · by_contra hn
      exact hboff t hp (hDT (hBad hn))
  obtain ⟨lifted,hl₀,hlift⟩ := lift_halfRay hF hFD hMapCover base hbU
    (hCD hθ) (by rw [hb₀,hRad₀])
  have hloff (t : Half) (ht : 0<(t:ℝ)) : lifted.path t∉T := fun hn=>
    hboff t ht (hlift t ▸ hFT hn)
  have heq : ∀ t : Half,(t:ℝ)≤τ → lifted.path t=r.toHalf.path t :=
    lift_initial_segment_unique hMapCover lifted r.toHalf τ hτ hτ'
      (fun t _=>by rw [hlift t]; exact hbU t)
      (fun t ht=>by rw [←hbEq t ht]; exact hbU t)
      (fun t ht=>by rw [hlift t,hbEq t ht])
      (by rw [hl₀,hRad₀])
  let rg := HalfRay.extendReal_vertical lifted
  have hrg₀ : (HalfRay.extendReal lifted) 0∈C := by
    rw [(show HalfRay.extendReal lifted 0=lifted.path halfZero from HalfRay.extendReal_eq lifted halfZero),hl₀]
    exact hθ
  have hrOff : ∀ t∈Ioo (0:ℝ) 1,HalfRay.extendReal lifted t∉T :=
    fun t ht=>by
      let u : Half := ⟨t,⟨ht.1.le,ht.2⟩⟩
      rw [show HalfRay.extendReal lifted t=lifted.path u from HalfRay.extendReal_eq lifted u]
      exact hloff u ht.1
  have hgerm : EqOn (HalfRay.extendReal lifted) (radialAccess Ψ θ) (Ioo 0 τ) :=
    fun t ht=>by
      let u : Half := ⟨t,⟨ht.1.le,ht.2.trans hτ'⟩⟩
      rw [show HalfRay.extendReal lifted t=lifted.path u from HalfRay.extendReal_eq lifted u]
      exact heq u ht.2.le
  have hLr := actual_shared_germ_homotopic E A hC hCD hDT hne honto hCover hFib rg r
    hrg₀ (by simpa [radialAccess,radialHeight,boundaryAngles] using hθ) hrOff (radial_off_hull E θ) hτ hτ' hgerm
  change (HalfRay.extendReal_vertical lifted).toHalf.Homotopic r.toHalf at hLr
  rw [HalfRay.extendReal_toHalf] at hLr
  obtain ⟨K,hK,hK₀,hK₁⟩ := exterior_same_component_open_homotopy E hC hCD hDT hne
    (h.move hAlign) (radial_lifted hθ)
  have hgR := A.close_open_exterior_homotopy hK g r hK₀ hK₁
  exact ⟨base,lifted,(hb₀.trans (congrArg F hRad₀)).symm ▸ hLeaf,hboff,hlift,
    hgR.trans hLr.symm⟩

end
end GeneralMultibrot.PrimitiveAccessExhaustion
