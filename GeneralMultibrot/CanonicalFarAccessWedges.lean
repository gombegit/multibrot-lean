/-
Private general-degree Multibrot. A pair of actual proper nonradial
near-end access arms with exact radial far continuations determines
two genuine occupied physical wedges. Their labels are derived at
infinity, where the actual exterior chart is a true annular cover.
This separates consecutive directions without any LC assumption.
-/
module
public import GeneralMultibrot.CanonicalProperAccessPair
public import GeneralMultibrot.PrimitiveExteriorSeparation

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PrimitiveExteriorSeparation (no_integer_turn)
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)
open GeneralMultibrot.CanonicalIdeal (upperHP)

def farAccessWedge (φ : ℂ→ℂ) (H a b : ℝ) : Set ℂ :=
  (φ∘stripExp) '' (Ioi H ×ˢ Ioo a b)

lemma far_wedge_exterior {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    {H a b : ℝ} (hH : 0<H) : farAccessWedge φ H a b⊆Kᶜ := by
  rintro z ⟨q,hq,rfl⟩
  exact E.phi_maps (by change 1<‖stripExp q‖;rw [stripExp_norm];exact Real.one_lt_exp_iff.mpr (hH.trans hq.1))

lemma far_wedge_preconnected {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    {H a b : ℝ} (hH : 0<H) : IsPreconnected (farAccessWedge φ H a b) :=
  (isPreconnected_Ioi.prod isPreconnected_Ioo).image _
    (E.phi_diff.continuousOn.comp continuous_stripExp.continuousOn
      (fun q hq=>by change 1<‖stripExp q‖;rw [stripExp_norm];exact Real.one_lt_exp_iff.mpr (hH.trans hq.1)))

/-- Far wedges cannot meet a landed access arm at a phase outside
their angular interval (modulo all turns). Its nonradial near-tail
cannot meet the wedge either because its true exterior height is low. -/
lemma far_wedge_avoids_arm {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    {p : ℂ} (hp : p∈K) {H a b s : ℝ} (hH : 0<H) (A : FarAccessArm K φ θ p H s)
    (hNo : ∀ x∈Ioo a b,∀ n : ℤ,x≠s+n) :
    Disjoint (farAccessWedge φ H a b) (A.f '' Ici 0) := by
  rw [disjoint_left]
  rintro z ⟨q,hq,rfl⟩ ⟨t,ht,he⟩
  have hqe : stripExp q∈exterior := by
    change 1<‖stripExp q‖;rw [stripExp_norm];exact Real.one_lt_exp_iff.mpr (hH.trans hq.1)
  change A.f t=φ (stripExp q) at he
  have hθ := congrArg θ he
  change θ (A.f t)=θ (φ (stripExp q)) at hθ
  rw [E.left _ hqe] at hθ
  rcases ht.eq_or_lt with ht|ht
  · subst t;exact E.phi_maps hqe (by rw [←he,A.zero];exact hp)
  by_cases h : t<H
  · have hn := A.near t ⟨ht,h⟩
    rw [hθ,stripExp_norm] at hn
    exact (not_lt_of_ge (Real.exp_le_exp.mpr hq.1.le)) hn
  · have he' : stripExp (t,s)∈exterior := by
      change 1<‖stripExp (t,s)‖;rw [stripExp_norm];exact Real.one_lt_exp_iff.mpr ht
    rw [A.far t (le_of_not_gt h),E.left _ he'] at hθ
    obtain ⟨_,n,hn⟩ := (stripExp_fibers s q.2 t q.1).mp hθ
    exact hNo q.2 hq.2 n hn

/-- Whenever the two arms are exactly radial beyond H, all exterior
points beyond H not on the pair lie in one of their two far wedges. -/
lemma far_exterior_wedge_cover {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    {p : ℂ} {H a b : ℝ} (hH : 0<H) (hab : a<b) (hb : b<a+1)
    (A : FarAccessArm K φ θ p H a) (B : FarAccessArm K φ θ p H b)
    {z : ℂ} (hzK : z∈Kᶜ) (hzH : Real.exp H<‖θ z‖)
    (hz : z∉A.f '' Ici 0∪B.f '' Ici 0) :
    z∈farAccessWedge φ H a b∨z∈farAccessWedge φ H b (a+1) := by
  obtain ⟨q,_,hqz⟩ := stripExp_onto (norm_pos_iff.mp (Real.exp_pos H |>.trans hzH))
  have hqH : H<q.1 := by
    apply Real.exp_lt_exp.mp
    simpa [←stripExp_norm q,hqz] using hzH
  obtain ⟨n,hn,hn'⟩ := shifted_fundamental a q.2
  let x := q.2-(n:ℝ)
  have hxa : a≤x := by dsimp [x];linarith
  have hx1 : x<a+1 := by dsimp [x];push_cast at hn';linarith
  have he : stripExp (q.1,x)=θ z := by
    have h := stripExp_period q.1 x n
    rw [show x+(n:ℝ)=q.2 by dsimp [x];ring] at h
    exact h.symm.trans hqz
  have hpz : φ (stripExp (q.1,x))=z := by rw [he,E.right _ hzK]
  have hxa' : a<x := by
    by_contra hn'
    have h : x=a := le_antisymm (le_of_not_gt hn') hxa
    apply hz
    exact Or.inl ⟨q.1,(hH.trans hqH).le,by rw [A.far _ hqH.le,←h,hpz]⟩
  rcases lt_trichotomy x b with h|h|h
  · exact Or.inl ⟨(q.1,x),⟨hqH,⟨hxa',h⟩⟩,hpz⟩
  · exact False.elim (hz (Or.inr ⟨q.1,(hH.trans hqH).le,by rw [B.far _ hqH.le,←h,hpz]⟩))
  · exact Or.inr ⟨(q.1,x),⟨hqH,⟨h,hx1⟩⟩,hpz⟩

/-- Any actual plane homeomorphism takes the two halfplanes to
unbounded sets, giving arbitrarily far points in both physical sides. -/
lemma physical_halfplane_far (k : ℂ ≃ₜ ℂ) (R : ℝ) :
    (∃ z, R<‖z‖∧0<(k z).im)∧(∃ z,R<‖z‖∧(k z).im<0) := by
  have aux (W : Set ℂ) (hW : ∀ M : ℝ,∃ w∈W,M<‖w‖) :
      ∃ z,R<‖z‖∧k z∈W := by
    by_contra hn
    have hb : IsBounded (k⁻¹' W) := isBounded_iff_forall_norm_le.mpr
      ⟨R,fun z hz=>le_of_not_gt (fun he=>hn ⟨z,he,hz⟩)⟩
    have hc : IsCompact (closure (k⁻¹' W)) := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩
    obtain ⟨M,hM⟩ := (hc.image k.continuous).isBounded.exists_norm_le
    obtain ⟨w,hw,hwM⟩ := hW M
    exact (not_lt_of_ge (hM w ⟨k.symm w,subset_closure (by rwa [mem_preimage,k.apply_symm_apply]),k.apply_symm_apply _⟩)) hwM
  have hU (M : ℝ) : ∃ w∈upperHP,M<‖w‖ := by
    refine ⟨((|M|+1:ℝ):ℂ)*I,by simp [upperHP,show 0 < |M| + 1 by positivity],?_⟩
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith [le_abs_self M]
  let D : Set ℂ := {w|w.im<0}
  have hD (M : ℝ) : ∃ w∈D,M<‖w‖ := by
    refine ⟨-((|M|+1:ℝ):ℂ)*I,by simp [D];linarith [abs_nonneg M],?_⟩
    rw [norm_mul,norm_I,mul_one,norm_neg,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith [le_abs_self M]
  exact ⟨aux upperHP hU,aux D hD⟩

/-- Exact genuinely occupied far angular sectors of an arbitrary
actual completed nonradial-near access pair landing at p. -/
theorem actual_far_access_pair_wedges {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    (hK : IsCompact K) {p : ℂ} (hp : p∈K)
    {H a b : ℝ} (hH : 0<H) (hab : a<b) (hb : b<a+1)
    (A : FarAccessArm K φ θ p H a) (B : FarAccessArm K φ θ p H b)
    (hDis : Disjoint (A.f '' Ioi 0) (B.f '' Ioi 0)) (hPhase : A.phase≠B.phase) :
    ∃ U W : Set ℂ,IsOpen U∧IsOpen W∧IsPreconnected U∧IsPreconnected W∧Disjoint U W ∧
      U∪W=(A.f '' Ici 0∪B.f '' Ici 0)ᶜ ∧
      farAccessWedge φ H a b⊆U ∧ farAccessWedge φ H b (a+1)⊆W ∧
      (U∩K).Nonempty∧(W∩K).Nonempty := by
  obtain ⟨L,hEmb,hL0,hLn,hLp,hLK,hDA,hDB⟩ := actual_access_pair_line E hp hH A B hDis
  obtain ⟨k,hk,hKpos,hKneg⟩ := actual_distinct_access_pair_occupied_sides E hK hp hEmb hL0 hLK hPhase hDA hDB
  let U : Set ℂ := {z|0<(k z).im}
  let W : Set ℂ := {z|(k z).im<0}
  let G := A.f '' Ici 0∪B.f '' Ici 0
  have hG : range L=G := by
    ext z;constructor
    · rintro ⟨t,rfl⟩
      rcases lt_trichotomy t 0 with h|rfl|h
      · exact Or.inl ⟨-t,(neg_pos.mpr h).le,(hLn _ h).symm⟩
      · exact Or.inl ⟨0,le_rfl,A.zero.trans hL0.symm⟩
      · exact Or.inr ⟨t,h.le,(hLp _ h).symm⟩
    · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
      · rcases ht.eq_or_lt with h|h
        · subst t;exact ⟨0,hL0.trans A.zero.symm⟩
        · exact ⟨-t,by rw [hLn _ (neg_neg_of_pos h),neg_neg]⟩
      · rcases ht.eq_or_lt with h|h
        · subst t;exact ⟨0,hL0.trans B.zero.symm⟩
        · exact ⟨t,hLp _ h⟩
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_im.comp k.continuous)
  have hWo : IsOpen W := isOpen_lt (continuous_im.comp k.continuous) continuous_const
  have hUc : IsPreconnected U := by
    have he : U=k.symm '' upperHP := by
      ext z;constructor
      · exact fun hz=>⟨k z,hz,k.symm_apply_apply _⟩
      · rintro ⟨w,hw,rfl⟩
        change 0<(k (k.symm w)).im
        rw [k.apply_symm_apply];exact hw
    rw [he]
    exact ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm).isPreconnected.image _ k.symm.continuous.continuousOn
  have hWc : IsPreconnected W := by
    have he : W=k.symm ''{z : ℂ|z.im<0} := by
      ext z;constructor
      · exact fun hz=>⟨k z,hz,k.symm_apply_apply _⟩
      · rintro ⟨w,hw,rfl⟩
        change (k (k.symm w)).im<0
        rw [k.apply_symm_apply];exact hw
    rw [he]
    exact ((convex_Iio (0:ℝ)).linear_preimage Complex.imLm).isPreconnected.image _ k.symm.continuous.continuousOn
  have hUW : Disjoint U W := by
    rw [disjoint_left]
    intro z hz hz'
    change 0<(k z).im at hz
    change (k z).im<0 at hz'
    linarith
  have hFull : U∪W=Gᶜ := by
    rw [←hG];ext z
    constructor
    · rintro (hz|hz) ⟨t,rfl⟩
      · change 0<(k (L t)).im at hz
        rw [hk t] at hz;simp at hz
      · change (k (L t)).im<0 at hz
        rw [hk t] at hz;simp at hz
    · intro hz
      have hne : (k z).im≠0 := by
        intro he
        have hz' : k z=((k z).re:ℂ) := by apply Complex.ext <;> simp [he]
        exact hz ⟨(k z).re,k.injective ((hk _).trans hz'.symm)⟩
      rcases lt_or_gt_of_ne hne with h|h
      · exact Or.inr h
      · exact Or.inl h
  let E₁ := farAccessWedge φ H a b
  let E₂ := farAccessWedge φ H b (a+1)
  have hE1 : E₁⊆Gᶜ := by
    intro z hz hG'
    have hA := far_wedge_avoids_arm E hp hH A (a:=a) (b:=b)
      (fun x hx n=>no_integer_turn hx.1 (hx.2.trans hb) n)
    have hB := far_wedge_avoids_arm E hp hH B (a:=a) (b:=b) (fun x hx n he=>
      no_integer_turn hx.2 (by linarith [hx.1,hb]) (-n) (by push_cast;linarith))
    exact hG'.elim (fun he=>disjoint_left.mp hA hz he) (fun he=>disjoint_left.mp hB hz he)
  have hE2 : E₂⊆Gᶜ := by
    intro z hz hG'
    have hA := far_wedge_avoids_arm E hp hH A (a:=b) (b:=a+1)
      (fun x hx n=>no_integer_turn (hab.trans hx.1) hx.2 n)
    have hB := far_wedge_avoids_arm E hp hH B (a:=b) (b:=a+1)
      (fun x hx n=>no_integer_turn hx.1 (by linarith [hx.2,hab]) n)
    exact hG'.elim (fun he=>disjoint_left.mp hA hz he) (fun he=>disjoint_left.mp hB hz he)
  have assign (Z : Set ℂ) (hZ : IsPreconnected Z) (hZs : Z⊆Gᶜ) : Z⊆U∨Z⊆W := by
    by_cases he : (Z∩U).Nonempty
    · exact Or.inl (hZ.subset_left_of_subset_union hUo hWo hUW (hFull.symm ▸ hZs) he)
    · exact Or.inr (fun z hz=>(show z∈U∪W from hFull.symm ▸ hZs hz).resolve_left (fun h=>he ⟨z,hz,h⟩))
  obtain ⟨M,hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R,hR⟩ := E.phi_bdd (Real.exp H+1)
  obtain ⟨⟨z,hz,hu⟩,w,hw,hv⟩ := physical_halfplane_far k (max M R)
  have hFar {z : ℂ} (hz : max M R<‖z‖) : z∈Kᶜ∧Real.exp H<‖θ z‖ := by
    have hzo : z∈Kᶜ := fun he=>not_lt_of_ge (hM z he) ((le_max_left M R).trans_lt hz)
    refine ⟨hzo,?_⟩
    by_contra! he
    have hh := hR (θ z) (E.theta_maps hzo) (by linarith)
    rw [E.right _ hzo] at hh
    exact not_lt_of_ge hh ((le_max_right M R).trans_lt hz)
  obtain ⟨hzK,hzH⟩ := hFar hz
  obtain ⟨hwK,hwH⟩ := hFar hw
  have hzG : z∉G := by change z∈Gᶜ;rw [←hFull];exact Or.inl hu
  have hwG : w∉G := by change w∈Gᶜ;rw [←hFull];exact Or.inr hv
  have hzE : z∈E₁∨z∈E₂ := far_exterior_wedge_cover E hH hab hb A B hzK hzH hzG
  have hwE : w∈E₁∨w∈E₂ := far_exterior_wedge_cover E hH hab hb A B hwK hwH hwG
  have hK1 : (U∩K).Nonempty := by obtain ⟨z,hz,he⟩ := hKpos;exact ⟨z,he,hz⟩
  have hK2 : (W∩K).Nonempty := by obtain ⟨z,hz,he⟩ := hKneg;exact ⟨z,he,hz⟩
  rcases assign E₁ (far_wedge_preconnected E hH) hE1 with h1|h1 <;>
    rcases assign E₂ (far_wedge_preconnected E hH) hE2 with h2|h2
  · exact False.elim (disjoint_left.mp hUW (hwE.elim (fun h=>h1 h) (fun h=>h2 h)) hv)
  · exact ⟨U,W,hUo,hWo,hUc,hWc,hUW,hFull,h1,h2,hK1,hK2⟩
  · exact ⟨W,U,hWo,hUo,hWc,hUc,hUW.symm,by rw [union_comm];exact hFull,h1,h2,hK2,hK1⟩
  · exact False.elim (disjoint_left.mp hUW hu (hzE.elim (fun h=>h1 h) (fun h=>h2 h)))

end GeneralMultibrot.CanonicalFullContinuum
