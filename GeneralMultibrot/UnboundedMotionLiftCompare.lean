/- Actual continuous lifts of holomorphic motions through finite-puncture
universal covers. The relative lift of two motions agreeing on all
punctures and the base mark commutes with every deck transformation.
This is the topological part of Jaswal §7.1(b). -/
module
public import GeneralMultibrot.UnboundedMotionDisplace
public import GeneralMultibrot.ActualHolomorphicMotion
public import GeneralMultibrot.UnboundedPunctureCharts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.Slod
open GeneralMultibrot.UnboundedMotionDisplaceAux GeneralMultibrot.UnboundedMotionDisplace
namespace GeneralMultibrot.UnboundedMotionLiftCompare
set_option maxHeartbeats 2200000

/-- Continuous lift over a convex domain in any real normed space. -/
theorem actual_lift_convex {Y:Set ℂ}{P:ℂ→ℂ}(B:Univ Y P)(hY:IsOpen Y)
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {S:Set E}(hS:Convex ℝ S){K:E→ℂ}(hK:ContinuousOn K S)(hKY:MapsTo K S Y)
    {a:E}{b:ℂ}(ha:a∈S)(hb:b∈ball (0:ℂ) 1)(he:P b=K a):
    ∃G:E→ℂ,ContinuousOn G S∧MapsTo G S (ball 0 1)∧
      (∀z∈S,P (G z)=K z)∧G a=b:=by
  classical
  letI:ContractibleSpace S:=hS.contractibleSpace ⟨a,ha⟩
  letI:LocallyPathConnectedSpace S:=hS.locallyPathConnectedSpace
  let K':C(S,Y):=⟨fun z=>⟨K z,hKY z.2⟩,(continuousOn_iff_continuous_domRestrict.mp hK).subtype_mk _⟩
  obtain ⟨F,⟨hF0,hF⟩,_⟩:=(B.toDCov.isCov isOpen_ball hY).existsUnique_continuousMap_lifts K'
    ⟨a,ha⟩ ⟨b,hb⟩ (Subtype.ext he)
  let δ:E→ℂ:=fun z=>if hz:z∈S then (F ⟨z,hz⟩:ℂ) else b
  have hδ (z:E)(hz:z∈S):δ z=(F ⟨z,hz⟩:ℂ):=dif_pos hz
  refine ⟨δ,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict];exact (continuous_subtype_val.comp F.continuous).congr (fun z=>(hδ _ z.2).symm)
  · intro z hz;rw [hδ z hz];exact (F ⟨z,hz⟩).2
  · intro z hz;rw [hδ z hz];exact congrArg Subtype.val (congrFun hF ⟨z,hz⟩)
  · rw [hδ a ha,hF0]

structure Based (Y:Set ℂ)(α:ℂ)(P:ℂ→ℂ):Prop where
  univ:Univ Y P
  zero:P 0=α

structure Lift (P Q:ℂ→ℂ)(H:ℂ≃ₜℂ)(h:ℂ→ℂ):Prop where
  cont:ContinuousOn h (ball 0 1)
  maps:∀u∈ball (0:ℂ) 1,h u∈ball (0:ℂ) 1
  eq:∀u∈ball (0:ℂ) 1,Q (h u)=H (P u)
  zero:h 0=0

lemma Based.diff {Y:Set ℂ}{α:ℂ}{P:ℂ→ℂ}(B:Based Y α P):DifferentiableOn ℂ P (ball 0 1):=B.univ.diff
lemma Based.maps {Y:Set ℂ}{α:ℂ}{P:ℂ→ℂ}(B:Based Y α P):∀u∈ball (0:ℂ) 1,P u∈Y:=fun u hu=>B.univ.maps hu
lemma Based.lift_uniq {Y:Set ℂ}{α:ℂ}{P:ℂ→ℂ}(B:Based Y α P)
    {T:Type*}[TopologicalSpace T]{S:Set T}(hS:IsPreconnected S){F G:T→ℂ}
    (hF:ContinuousOn F S)(hG:ContinuousOn G S)(hFm:∀t∈S,F t∈ball (0:ℂ) 1)
    (hEq:∀t∈S,P (F t)=P (G t)){a:T}(ha:a∈S)(he:F a=G a):
    ∀ t∈S,F t=G t:=by
  exact lift_eq hS hF hG (fun t ht=>B.univ.inj_near (mem_ball1.1 (hFm t ht))) hEq ha he

theorem actual_based_motion_lift {Y Y':Set ℂ}{α α':ℂ}{P Q:ℂ→ℂ}(B:Based Y α P)(B':Based Y' α' Q)
    (hY':IsOpen Y'){H:ℂ≃ₜℂ}(hH:MapsTo H Y Y')(hα:H α=α'):
    ∃h:ℂ→ℂ,Lift P Q H h:=by
  obtain ⟨h,hc,hm,he,h0⟩:=actual_lift_convex B'.univ hY' (convex_ball (0:ℂ) 1)
    (H.continuous.comp_continuousOn B.diff.continuousOn) (fun u hu=>hH (B.maps u hu))
    (a := (0:ℂ)) (b := (0:ℂ)) zero_D zero_D (by rw [B'.zero,Function.comp_apply,B.zero,hα])
  exact ⟨h,hc,fun u hu=>hm hu,he,h0⟩

theorem Lift.inverse {Y Y':Set ℂ}{α α':ℂ}{P Q h:ℂ→ℂ}{H:ℂ≃ₜℂ}
    (L:Lift P Q H h)(B:Based Y α P)(B':Based Y' α' Q)(hY:IsOpen Y)
    (hH:∀z,H z∈Y'↔z∈Y)(hα:H α=α'):
    ∃k:ℂ→ℂ,Lift Q P H.symm k ∧
      (∀u∈ball (0:ℂ) 1,k (h u)=u)∧(∀v∈ball (0:ℂ) 1,h (k v)=v):=by
  have hH':MapsTo H.symm Y' Y:=fun z hz=>(hH (H.symm z)).1 (by rwa [H.apply_symm_apply])
  obtain ⟨k,K⟩:=actual_based_motion_lift B' B hY hH' (by rw [←hα,H.symm_apply_apply])
  have hPre:IsPreconnected (ball (0:ℂ) 1):=(convex_ball _ _).isPreconnected
  refine ⟨k,K,B.lift_uniq hPre (K.cont.comp L.cont L.maps) continuousOn_id
    (fun u hu=>K.maps _ (L.maps u hu)) (fun u hu=>by rw [K.eq _ (L.maps u hu),L.eq u hu,H.symm_apply_apply])
    zero_D (by rw [L.zero,K.zero]),?_⟩
  exact B'.lift_uniq hPre (L.cont.comp K.cont K.maps) continuousOn_id
    (fun u hu=>L.maps _ (K.maps u hu)) (fun u hu=>by rw [L.eq _ (K.maps u hu),K.eq u hu,H.apply_symm_apply])
    zero_D (by rw [K.zero,L.zero])


lemma actual_relative_lift_commutes {M M' : Motion} {W : Finset ℂ} {s α α' : ℂ} {π π' h h' k' : ℂ → ℂ} (hs : ‖s‖ ≤ 1 / 2)
    (hW : ∀ t ∈ ball (0 : ℂ) 1, ∀ w ∈ W, M.H t w = M'.H t w) (hα : ∀ t ∈ ball (0 : ℂ) 1, M.H t α = M'.H t α)
    (B : Based (W : Set ℂ)ᶜ α π) (B' : Based (M.H s '' W)ᶜ α' π') (L : Lift π π' (M.H s) h)
    (L' : Lift π π' (M'.H s) h') (hk : ∀ u ∈ ball (0 : ℂ) 1, k' (h' u) = u) {g : ℂ → ℂ} (hg : ContinuousOn g (ball 0 1))
    (hgm : ∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1 ∧ π (g u) = π u) : ∀ u ∈ ball (0 : ℂ) 1,
      k' (h (g u)) = g (k' (h u)) := by
  set S : Set (ℝ × ℂ) := Ioo (-2) 2 ×ˢ ball 0 1 with hS
  have hSo : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hSc : Convex ℝ S := (convex_Ioo _ _).prod (convex_ball _ _)
  have hts : ∀ t ∈ Ioo (-2 : ℝ) 2, (t : ℂ) * s ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, norm_real]
    have : ‖t‖ < 2 := by rw [Real.norm_eq_abs, abs_lt]; exact ht
    nlinarith [norm_nonneg s, norm_nonneg t]
  set K : ℝ × ℂ → ℂ := fun p => (M'.H (p.1 * s)).symm (M.H (p.1 * s) (π p.2)) with hK
  have hKc : ContinuousOn K S := by
    have h1 : ContinuousOn (fun p : ℝ × ℂ => M.H (p.1 * s) (π p.2)) S :=
      M.cont.comp (f := fun p : ℝ × ℂ => ((p.1 : ℂ) * s, π p.2)) (ContinuousOn.prodMk (by fun_prop)
        (B.diff.continuousOn.comp continuousOn_snd fun p hp => hp.2)) fun p hp => ⟨hts _ hp.1, trivial⟩
    exact M'.cont_symm.comp (f := fun p : ℝ × ℂ => ((p.1 : ℂ) * s, M.H (p.1 * s) (π p.2))) (ContinuousOn.prodMk (by fun_prop) h1)
      fun p hp => ⟨hts _ hp.1, trivial⟩
  have hKY : ∀ p ∈ S, K p ∈ (W : Set ℂ)ᶜ := fun p hp hw => by
    have h1 := hW _ (hts _ hp.1) _ hw
    have h2 : M'.H (p.1 * s) (K p) = M.H (p.1 * s) (π p.2) := by simp [hK]
    rw [h2] at h1
    have h3 := (M.H (p.1 * s)).injective h1
    rw [h3] at hw
    exact B.maps _ hp.2 hw
  have h00 : ((0 : ℝ), (0 : ℂ)) ∈ S := ⟨by constructor <;> norm_num, zero_D⟩
  have hK0 : ∀ u, K (0, u) = π u := fun u => by
    have h1 : M'.H (((0 : ℝ) : ℂ) * s) (π u) = M.H (((0 : ℝ) : ℂ) * s) (π u) := by
      rw [ofReal_zero, zero_mul, M.start, M'.start]
    simp only [hK]; rw [← h1]; simp
  obtain ⟨G, hG1, hg2, hG3, hG4⟩ := actual_lift_convex B.univ W.finite_toSet.isClosed.isOpen_compl hSc hKc hKY h00 zero_D (by rw [hK0])
  have hG2:∀p∈S,G p∈ball (0:ℂ) 1:=fun p hp=>hg2 hp
  have preconn_D:IsPreconnected (ball (0:ℂ) 1):=(convex_ball _ _).isPreconnected
  have hI : IsPreconnected (Ioo (-2 : ℝ) 2) := isPreconnected_Ioo
  have hI0 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have hI1 : (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have hGt : ∀ t ∈ Ioo (-2 : ℝ) 2, ContinuousOn (fun u => G (t, u)) (ball 0 1) := fun t ht =>
    hG1.comp (by fun_prop) fun u hu => ⟨ht, hu⟩
  have hGu : ∀ u ∈ ball (0 : ℂ) 1, ContinuousOn (fun t : ℝ => G (t, u)) (Ioo (-2) 2) := fun u hu =>
    hG1.comp (by fun_prop) fun t ht => ⟨ht, hu⟩
  have g0 : ∀ u ∈ ball (0 : ℂ) 1, G (0, u) = u := B.lift_uniq preconn_D (hGt 0 hI0) continuousOn_id
    (fun u hu => hG2 _ ⟨hI0, hu⟩) (fun u hu => by rw [hG3 _ ⟨hI0, hu⟩, hK0]) zero_D hG4
  have g1 : ∀ t ∈ Ioo (-2 : ℝ) 2, G (t, 0) = 0 := B.lift_uniq hI (hGu 0 zero_D) continuousOn_const
    (fun t ht => hG2 _ ⟨ht, zero_D⟩) (fun t ht => by
      rw [hG3 _ ⟨ht, zero_D⟩, B.zero]
      simp only [hK, B.zero]
      rw [hα _ (hts t ht)]; simp) hI0 hG4
  have hK1 : ∀ u, K (1, u) = (M'.H s).symm (M.H s (π u)) := fun u => by simp only [hK, ofReal_one, one_mul]
  have g2 : ∀ u ∈ ball (0 : ℂ) 1, h' (G (1, u)) = h u := B'.lift_uniq preconn_D
    (L'.cont.comp (hGt 1 hI1) fun u hu => hG2 (1, u) ⟨hI1, hu⟩) L.cont (fun u hu => L'.maps _ (hG2 (1, u) ⟨hI1, hu⟩))
    (fun u hu => by
      have e := hG3 (1, u) ⟨hI1, hu⟩
      rw [hK1] at e
      change π' (h' (G (1, u))) = _
      rw [L'.eq _ (hG2 (1, u) ⟨hI1, hu⟩), e, L.eq u hu, Homeomorph.apply_symm_apply]) zero_D
    (by rw [g1 1 hI1, L'.zero, L.zero])
  have g3 : ∀ u ∈ ball (0 : ℂ) 1, k' (h u) = G (1, u) := fun u hu => by rw [← g2 u hu, hk _ (hG2 (1, u) ⟨hI1, hu⟩)]
  intro u hu
  rw [g3 _ (hgm u hu).1, g3 u hu]
  refine (B.lift_uniq hI (F := fun t : ℝ => g (G (t, u))) (G := fun t : ℝ => G (t, g u))
    (hg.comp (hGu u hu) fun t ht => hG2 (t, u) ⟨ht, hu⟩) (hGu _ (hgm u hu).1)
    (fun t ht => (hgm _ (hG2 (t, u) ⟨ht, hu⟩)).1) (fun t ht => ?_) hI0 ?_ 1 hI1).symm
  · rw [(hgm _ (hG2 (t, u) ⟨ht, hu⟩)).2, hG3 (t, u) ⟨ht, hu⟩, hG3 (t, g u) ⟨ht, (hgm u hu).1⟩]
    simp only [hK]; rw [(hgm u hu).2]
  · rw [g0 u hu, g0 _ (hgm u hu).1]


end GeneralMultibrot.UnboundedMotionLiftCompare
