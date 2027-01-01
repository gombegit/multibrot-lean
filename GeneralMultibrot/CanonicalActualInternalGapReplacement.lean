/-
Private general-degree Multibrot. Exact internal gap fixed-end
avoidance from two already matched actual fine marked classes.
Their starting marks lie in one true low interval; their terminal
marks lie in one true lower interval of an actual chosen terminal
cover (identity for same flower or genuine far transition). Actual
small end rectangles are physically avoiding. Choose real positive
truncations of both paths; the original coarse positive endpoint
tails stay in the actual avoiding neighborhood. Genuine covering
lift comparison then gives a fixed-end homotopy of the original
coarse physical gap to an avoiding representative. No assumed
coarse phase compatibility of the truncations.
-/
module
public import GeneralMultibrot.CanonicalActualInvariantAvoidance

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 2200000

/-- Actual parametrized compact strip subpath, with its original
positive times made explicit. -/
def actual_strip_subpath {h : ℝ} (α : C(I,ℂ)) {s t : I} (hst : s≤t)
    (hS : ∀ u∈Icc s t,α u∈S h) :
    Path (⟨α s,hS s ⟨le_rfl,hst⟩⟩:S h) ⟨α t,hS t ⟨hst,le_rfl⟩⟩ :=
  ⟨⟨fun u=>⟨α (Icc.convexComb s t u),hS _ ⟨Icc.le_convexComb hst u,Icc.convexComb_le hst u⟩⟩,
      (α.continuous.comp (Icc.continuous_convexComb s t)).subtype_mk _⟩,
    by apply Subtype.ext;change α (Icc.convexComb s t 0)=α s;simp,
    by apply Subtype.ext;change α (Icc.convexComb s t 1)=α t;simp⟩

/-- A full within-strip limit at a real interior marked coordinate
forces whole eventual low-rectangle membership. -/
lemma actual_tendsto_low_rect {α : Type*} {f : Filter α} {g : α→ℂ} {h l u τ x : ℝ}
    (hτ : 0<τ) (hx : x∈Ioo l u) (hg : Tendsto g f (𝓝[S h] (x:ℂ))) :
    ∀ᶠ t in f,g t∈lowRect l u τ := by
  have hre : ∀ᶠ t in f,(g t).re∈Ioo l u :=
    ((continuous_re.tendsto _).comp (hg.mono_right nhdsWithin_le_nhds)).eventually
      (show Ioo l u∈𝓝 ((x:ℂ).re) by simpa only [ofReal_re] using Ioo_mem_nhds hx.1 hx.2)
  have him : ∀ᶠ t in f,(g t).im<τ :=
    ((continuous_im.tendsto _).comp (hg.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (by simpa using hτ))
  filter_upwards [hre,him,hg.eventually self_mem_nhdsWithin] with t ha hb hs
  exact ⟨⟨ha.1.le,ha.2.le⟩,hs.1,hb⟩

/-- Actual proper path extended to the real parameter interval. -/
def actualProperPath {h e f : ℝ} {J K : Set ℝ} (α : ProperIdealPath h e f J K) :
    Path (α.path 0) (α.path 1) := ⟨α.path,rfl,rfl⟩

lemma actual_proper_lower_start_limit {h e : ℝ} {J L : Set ℝ}
    (α : ProperIdealPath h 0 e J L) :
    Tendsto (actualProperPath α).extend (𝓝[>] (0:ℝ)) (𝓝[S h] ((α.path 0).re:ℂ)) := by
  have h0 : α.path 0=((α.path 0).re:ℂ) := by apply Complex.ext <;> simp [α.start.2]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have he := ((actualProperPath α).continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    have hh : (actualProperPath α).extend 0=((α.path 0).re:ℂ) := (Path.extend_zero _).trans h0
    rwa [hh] at he
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact α.interior _ ht

/-- Actual finite initial/final truncations with common low/far
rectangles. The target cover P' may be the same cover (lower return)
or the genuine far-hole transition of a nontrivial Arc. Exact
terminal real marked limits are the previously proved actual
boundary transition limits. -/
theorem actual_internal_gap_from_marked_limits {Y Z : Set ℂ} (hZ : IsOpen Z) (hYZ : Y⊆Z)
    {N N' M : Filter ℂ} {P P' Q T R : ℂ→ℂ} {h k j e : ℝ}
    (A : AF Y N P h) (A' : AF Y N' P' j) (B : AF Z M Q k)
    (L : Lift P P' h j T R)
    {J K J' K' : Set ℝ} (α : ProperIdealPath h 0 e J K) (β : ProperIdealPath h 0 e J' K')
    {a b : S k} (γ : Path a b)
    (hOriginal : ∀ t∈Ioo (0:I) 1,P (α.path t)=Q (γ t))
    {D : Set ℂ} (hD : IsOpen D) (ha : Q a∈D) (hb : Q b∈D)
    (hβ : ∀ t∈Ioo (0:I) 1,P (β.path t)∈D)
    {l₀ u₀ τ₀ l₁ u₁ τ₁ x y : ℝ} (hτ₀ : 0<τ₀) (hτ₁ : 0<τ₁)
    (hα0 : (α.path 0).re∈Ioo l₀ u₀) (hβ0 : (β.path 0).re∈Ioo l₀ u₀)
    (hx : x∈Ioo l₁ u₁) (hy : y∈Ioo l₁ u₁)
    (hα1 : Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (x:ℂ)))
    (hβ1 : Tendsto (T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (y:ℂ)))
    (hLow₀ : ∀ z∈S h,z∈lowRect l₀ u₀ τ₀→P z∈D)
    (hLow₁ : ∀ z∈S j,z∈lowRect l₁ u₁ τ₁→P' z∈D) :
    ∃ δ : Path ((B.maps.restrict:S k→Z) a) ((B.maps.restrict:S k→Z) b),
      (∀ t,(δ t:ℂ)∈D)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ := by
  have hγc : Continuous (fun t:I=>Q (γ t)) :=
    (continuousOn_iff_continuous_domRestrict.mp B.diff.continuousOn).comp γ.continuous
  have hγ0 : (fun t:I=>Q (γ t)) 0∈D := by simpa using ha
  have hγ1 : (fun t:I=>Q (γ t)) 1∈D := by simpa using hb
  obtain ⟨ε,hε,hεD⟩ := Metric.mem_nhds_iff.mp ((hD.preimage hγc).mem_nhds hγ0)
  obtain ⟨ε',hε',hε'D⟩ := Metric.mem_nhds_iff.mp ((hD.preimage hγc).mem_nhds hγ1)
  have hαLow := actual_tendsto_low_rect hτ₀ hα0 (actual_proper_lower_start_limit α)
  have hβLow := actual_tendsto_low_rect hτ₀ hβ0 (actual_proper_lower_start_limit β)
  have hαFar := actual_tendsto_low_rect hτ₁ hx hα1
  have hβFar := actual_tendsto_low_rect hτ₁ hy hβ1
  have hsAev : ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) (min (1/2) ε) :=
    Ioo_mem_nhdsGT (lt_min (by norm_num) hε)
  have htAev : ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo (max (1/2) (1-ε')) (1:ℝ) :=
    Ioo_mem_nhdsLT (max_lt (by norm_num) (sub_lt_self _ hε'))
  have hsBev : ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) (1/2) := Ioo_mem_nhdsGT (by norm_num)
  have htBev : ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ioo (1/2:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨sA,hsA,hLα⟩ := (hsAev.and hαLow).exists
  obtain ⟨tA,htA,hRα⟩ := (htAev.and hαFar).exists
  obtain ⟨sB,hsB,hLβ⟩ := (hsBev.and hβLow).exists
  obtain ⟨tB,htB,hRβ⟩ := (htBev.and hβFar).exists
  have hsAi : sA∈Ioo (0:ℝ) 1 := ⟨hsA.1,(hsA.2.trans_le (min_le_left _ _)).trans (by norm_num)⟩
  have htAi : tA∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<1/2).trans
    ((le_max_left _ _).trans_lt htA.1),htA.2⟩
  have hsBi : sB∈Ioo (0:ℝ) 1 := ⟨hsB.1,hsB.2.trans (by norm_num)⟩
  have htBi : tB∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<1/2).trans htB.1,htB.2⟩
  let s : I := ⟨sA,hsAi.1.le,hsAi.2.le⟩
  let t : I := ⟨tA,htAi.1.le,htAi.2.le⟩
  let v : I := ⟨sB,hsBi.1.le,hsBi.2.le⟩
  let w : I := ⟨tB,htBi.1.le,htBi.2.le⟩
  have hst : s≤t := ((hsA.2.trans_le (min_le_left _ _)).trans
    ((le_max_left _ _).trans_lt htA.1)).le
  have hvw : v≤w := (hsB.2.trans htB.1).le
  have hsi : s∈Ioo (0:I) 1 := hsAi
  have hti : t∈Ioo (0:I) 1 := htAi
  have hvi : v∈Ioo (0:I) 1 := hsBi
  have hwi : w∈Ioo (0:I) 1 := htBi
  have hAS (z : I) (hz : z∈Icc s t) : α.path z∈S h :=
    α.interior _ ⟨hsi.1.trans_le hz.1,hz.2.trans_lt hti.2⟩
  have hBS (z : I) (hz : z∈Icc v w) : β.path z∈S h :=
    β.interior _ ⟨hvi.1.trans_le hz.1,hz.2.trans_lt hwi.2⟩
  let α₀ := actual_strip_subpath α.path hst hAS
  let β₀ := actual_strip_subpath β.path hvw hBS
  let γ₀ := γ.subpath s t
  have hαγ (p : I) : P (α₀ p)=Q (γ₀ p) := by
    change P (α.path (Icc.convexComb s t p))=Q (γ (Icc.convexComb s t p))
    exact hOriginal _ ⟨hsi.1.trans_le (Icc.le_convexComb hst p),
      (Icc.convexComb_le hst p).trans_lt hti.2⟩
  have hLα' : α.path s∈lowRect l₀ u₀ τ₀ := by
    rw [Path.extend_apply _ ⟨hsAi.1.le,hsAi.2.le⟩] at hLα
    exact hLα
  have hLβ' : β.path v∈lowRect l₀ u₀ τ₀ := by
    rw [Path.extend_apply _ ⟨hsBi.1.le,hsBi.2.le⟩] at hLβ
    exact hLβ
  have hRα' : T (α.path t)∈lowRect l₁ u₁ τ₁ := by
    change T ((actualProperPath α).extend tA)∈_ at hRα
    rw [Path.extend_apply _ ⟨htAi.1.le,htAi.2.le⟩] at hRα
    exact hRα
  have hRβ' : T (β.path w)∈lowRect l₁ u₁ τ₁ := by
    change T ((actualProperPath β).extend tB)∈_ at hRβ
    rw [Path.extend_apply _ ⟨htBi.1.le,htBi.2.le⟩] at hRβ
    exact hRβ
  have hJoin₀ := actual_fine_low_rectangle_join A (x:=⟨α.path s,hAS s ⟨le_rfl,hst⟩⟩)
    (y:=⟨β.path v,hBS v ⟨le_rfl,hvw⟩⟩) hLα' hLβ' hLow₀
  have hJoin₁ := actual_fine_far_rectangle_join A' L (x:=⟨α.path t,hAS t ⟨hst,le_rfl⟩⟩)
    (y:=⟨β.path w,hBS w ⟨hvw,le_rfl⟩⟩) hRα' hRβ' hLow₁
  have hOldL : JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D) : Set (S k)) a (γ s) := by
    let μ := γ.subpath 0 s
    refine ⟨μ.cast γ.source.symm rfl,fun p=>?_⟩
    apply hεD
    change dist ((Icc.convexComb (0:I) s p:I):ℝ) (0:ℝ)<ε
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Icc.convexComb _ _ _).2.1]
    exact (show ((Icc.convexComb (0:I) s p:I):ℝ)≤sA from Icc.convexComb_le s.2.1 p).trans_lt
      (hsA.2.trans_le (min_le_right _ _))
  have hOldR : JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D) : Set (S k)) (γ t) b := by
    let μ := γ.subpath t 1
    refine ⟨μ.cast rfl γ.target.symm,fun p=>?_⟩
    apply hε'D
    change dist ((Icc.convexComb t (1:I) p:I):ℝ) (1:ℝ)<ε'
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (Icc.convexComb _ _ _).2.2)]
    have hh : t≤Icc.convexComb t (1:I) p := Icc.le_convexComb (show t≤(1:I) from t.2.2) p
    have hle : tA≤((Icc.convexComb t (1:I) p:I):ℝ) := hh
    linarith [(le_max_right _ _).trans_lt htA.1]
  have hβ₀ (p : I) : P (β₀ p)∈D := by
    change P (β.path (Icc.convexComb v w p))∈D
    exact hβ _ ⟨hvi.1.trans_le (Icc.le_convexComb hvw p),
      (Icc.convexComb_le hvw p).trans_lt hwi.2⟩
  exact actual_internal_gap_fixed_end_avoidance hZ hYZ A B γ α₀ β₀ γ₀ hαγ hJoin₀ hJoin₁
    hβ₀ hOldL hOldR

end GeneralMultibrot.CanonicalFullContinuum
