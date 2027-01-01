/-
Private general-degree Multibrot.
Actual finite collapsed-fan excursion from its true canonical ideal
endpoint limits, not preselected convenient lift endpoints. The
continuous lift of the whole open middle segment has the marked real
ideal endpoint coordinates in a common allowed interval. We trim the
physical tails, choose the true lifted endpoints, and apply the convex
low canonical rectangle replacement.
-/
module
public import GeneralMultibrot.CanonicalLowMarkedRectangle

@[expose] public section
open Set Filter Topology Metric Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)

theorem actual_gap_replacement_from_ideal_limits {X : Type*} [TopologicalSpace X]
    {h : ℝ} (hh : 0<h) {p : S h→X} (hp : Continuous p)
    {x y : X} (γ : Path x y) {D : Set X} (hDo : IsOpen D) (hxD : x∈D) (hyD : y∈D)
    (ζ : ℝ→ℂ) (hζ : ContinuousOn ζ (Ioo 0 1))
    (hζS : MapsTo ζ (Ioo 0 1) (S h))
    (hProj : ∀ t (ht : t∈Ioo 0 1),p ⟨ζ t,hζS ht⟩=γ.extend t)
    {u v a b τ : ℝ} (hτ : 0<τ)
    (h0 : Tendsto ζ (𝓝[>] 0) (𝓝 (u:ℂ)))
    (h1 : Tendsto ζ (𝓝[<] 1) (𝓝 (v:ℂ)))
    (hu : u∈Ioo a b) (hv : v∈Ioo a b)
    (hLow : ∀ q : S h,(q:ℂ)∈lowRect a b τ→p q∈D) :
    ∃ β : Path x y,(∀ t,β t∈D)∧γ.Homotopic β := by
  let W : Set ℂ := {z| z.re∈Ioo a b ∧ z.im<τ}
  have hW : IsOpen W := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have huW : (u:ℂ)∈W := by change (u:ℂ).re∈Ioo a b∧(u:ℂ).im<τ; simpa using And.intro hu hτ
  have hvW : (v:ℂ)∈W := by change (v:ℂ).re∈Ioo a b∧(v:ℂ).im<τ; simpa using And.intro hv hτ
  have h0W := h0.eventually (hW.mem_nhds huW)
  have h1W := h1.eventually (hW.mem_nhds hvW)
  have hγ0 : γ.extend 0∈D := by simpa using hxD
  have hγ1 : γ.extend 1∈D := by simpa using hyD
  obtain ⟨δ₀,hδ₀,hD0⟩ := Metric.mem_nhds_iff.mp
    (γ.continuous_extend.continuousAt.tendsto.eventually (hDo.mem_nhds hγ0))
  obtain ⟨δ₁,hδ₁,hD1⟩ := Metric.mem_nhds_iff.mp
    (γ.continuous_extend.continuousAt.tendsto.eventually (hDo.mem_nhds hγ1))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),0<t∧t<min δ₀ (1/3) :=
    (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds (lt_min hδ₀ (by norm_num))))
  obtain ⟨s,hs,hsW⟩ := (hsmall.and h0W).exists
  have hbig : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),max (1-δ₁) (2/3)<t∧t<1 :=
    (show ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),max (1-δ₁) (2/3)<t from
      nhdsWithin_le_nhds (s:=Iio (1:ℝ)) (lt_mem_nhds (max_lt (by linarith : 1-δ₁<1) (by norm_num)))).and
      (show ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ),t<1 from self_mem_nhdsWithin)
  obtain ⟨t,ht,htW⟩ := (hbig.and h1W).exists
  have hs1 : s<1 := (hs.2.trans_le (min_le_right _ _)).trans (by norm_num)
  have ht0 : 0<t := (show 0<(2/3:ℝ) by norm_num).trans ((le_max_right _ _).trans_lt ht.1)
  have hst : s<t := by
    have h1 := hs.2.trans_le (min_le_right _ _)
    have h2 := (le_max_right (1-δ₁) (2/3:ℝ)).trans_lt ht.1
    linarith
  let s' : I := ⟨s,hs.1.le,hs1.le⟩
  let t' : I := ⟨t,ht0.le,ht.2.le⟩
  have hst' : s'≤t' := hst.le
  have hsI : s∈Ioo (0:ℝ) 1 := ⟨hs.1,hs1⟩
  have htI : t∈Ioo (0:ℝ) 1 := ⟨ht0,ht.2⟩
  let z : S h := ⟨ζ s,hζS hsI⟩
  let w : S h := ⟨ζ t,hζS htI⟩
  have hTs : (z:ℂ)∈lowRect a b τ :=
    ⟨⟨hsW.1.1.le,hsW.1.2.le⟩,⟨z.2.1,hsW.2⟩⟩
  have hTt : (w:ℂ)∈lowRect a b τ :=
    ⟨⟨htW.1.1.le,htW.1.2.le⟩,⟨w.2.1,htW.2⟩⟩
  have hC : ∀ r : I, ((Icc.convexComb s' t' r : I):ℝ)∈Ioo 0 1 := by
    intro r
    refine ⟨hs.1.trans_le (Icc.le_convexComb hst' r),?_⟩
    exact (show ((Icc.convexComb s' t' r : I):ℝ)≤t from Icc.convexComb_le hst' r).trans_lt ht.2
  let m : I→ℂ := fun r=>ζ (Icc.convexComb s' t' r)
  have hm : Continuous m := hζ.comp_continuous
    (continuous_subtype_val.comp (Icc.continuous_convexComb s' t')) hC
  let seg : Path z w := {
    toFun := fun r=>⟨m r,hζS (hC r)⟩
    continuous_toFun := hm.subtype_mk _
    source' := by ext; simp [m,z,s']
    target' := by ext; simp [m,w,t'] }
  have hxs : γ s'=p z := by
    have he := hProj s hsI
    rw [γ.extend_extends' (s':I)] at he
    exact he.symm
  have hyt : γ t'=p w := by
    have he := hProj t htI
    rw [γ.extend_extends' (t':I)] at he
    exact he.symm
  have hLift : (seg.map hp).cast hxs hyt=γ.subpath s' t' := by
    ext r
    have he := hProj (Icc.convexComb s' t' r) (hC r)
    rw [γ.extend_extends'] at he
    exact he
  have hStart : ∀ r∈Icc 0 s',γ r∈D := by
    intro r hr
    have he0 : (r:ℝ)≤s := hr.2
    have hr' : (r:ℝ)<δ₀ := he0.trans_lt (hs.2.trans_le (min_le_left _ _))
    have he : γ.extend (r:ℝ)∈D := hD0 (mem_ball.mpr (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg r.2.1]; exact hr'))
    simpa using he
  have hEnd : ∀ r∈Icc t' 1,γ r∈D := by
    intro r hr
    have hr' : 1-δ₁<(r:ℝ) := ((le_max_left _ _).trans_lt ht.1).trans_le hr.1
    have he : γ.extend (r:ℝ)∈D := hD1 (mem_ball.mpr (by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr r.2.2)]
      linarith))
    simpa using he
  exact replace_gap_canonical_rectangle hh hp γ seg hxs hyt hLift hTs hTt hLow hStart hEnd

end GeneralMultibrot.CanonicalFullContinuum
