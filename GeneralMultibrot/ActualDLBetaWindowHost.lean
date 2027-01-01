/- Actual normalized beta-side closed filled windows and their
true punctured host material in the old physical phase. The
zero-bin branch maps the entire selected closed material
bijectively, and the sole fixed beta preimage is beta itself.
Punctured connectivity follows from a one-point sector limb
gluing inside the actual noncut beta Julia set. -/
module
public import GeneralMultibrot.ActualDLContextFiniteConjugacy
public import GeneralMultibrot.ActualDLBetaAngularWindow
public import GeneralMultibrot.ActualDLCompactInverseChain
public import GeneralMultibrot.ActualBetaNoncut
public import GeneralMultibrot.ActualDLModelWindowChain
@[expose] public section
noncomputable section
open Set Function Topology Filter
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLContextFiniteConjugacy
open GeneralMultibrot.ActualDLBetaAngularWindow GeneralMultibrot.ActualDLCompactInverseChain
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualBetaNoncut
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualDLModelWindowChain GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualDLBetaWindowHost
set_option maxHeartbeats 2300000

/-- A true closed limb attached at a single vertex x retains
punctured connectedness upon removing a distinct noncut point β
of the full continuum. No local path connectedness is assumed. -/
theorem actual_single_contact_puncture_preconnected {M N:Set ℂ}{x β:ℂ}
    (hM:IsClosed M)(hN:IsClosed N)(hMN:M∩N={x})(hne:x≠β)
    (hβ:β∉N)(hC:IsPreconnected ((M∪N)\{β})):
    IsPreconnected (M\{β}):=by
  have hx:x∈M∩N:=hMN.symm ▸ mem_singleton _
  rw[isPreconnected_iff_subset_of_disjoint_closed]
  intro U V hU hV hCover hDis
  have hx':x∈M\{β}:=⟨hx.1,hne⟩
  rcases hCover hx' with hxU|hxV
  · let A:=(U∩M)∪N
    let B:=V∩M
    have hA:IsClosed A:=(hU.inter hM).union hN
    have hB:IsClosed B:=hV.inter hM
    have hAB:((M∪N)\{β})⊆A∪B:=by
      intro z hz
      rcases hz.1 with h|h
      · rcases hCover ⟨h,hz.2⟩ with h'|h'
        · exact Or.inl (Or.inl ⟨h',h⟩)
        · exact Or.inr ⟨h',h⟩
      · exact Or.inl (Or.inr h)
    have hNo:((M∪N)\{β})∩(A∩B)=∅:=by
      apply eq_empty_iff_forall_notMem.2
      intro z hz
      have hzM:z∈M\{β}:=⟨hz.2.2.2,hz.1.2⟩
      rcases hz.2.1 with h|h
      · have he:z∈(M\{β})∩(U∩V):=⟨hzM,h.1,hz.2.2.1⟩
        rw[hDis] at he;exact he
      · have he:z=x:=mem_singleton_iff.1 (hMN ▸ (show z∈M∩N from ⟨hzM.1,h⟩))
        have hh:x∈(M\{β})∩(U∩V):=⟨hx',hxU,he ▸ hz.2.2.1⟩
        rw[hDis] at hh;exact hh
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC A B hA hB hAB hNo with h|h
    · left;intro z hz
      rcases h ⟨Or.inl hz.1,hz.2⟩ with h'|h'
      · exact h'.1
      · exact (mem_singleton_iff.1 (hMN ▸ (show z∈M∩N from ⟨hz.1,h'⟩))).symm ▸ hxU
    · exact Or.inr (fun z hz=>(h ⟨Or.inl hz.1,hz.2⟩).1)
  · let A:=U∩M
    let B:=(V∩M)∪N
    have hA:IsClosed A:=hU.inter hM
    have hB:IsClosed B:=(hV.inter hM).union hN
    have hAB:((M∪N)\{β})⊆A∪B:=by
      intro z hz
      rcases hz.1 with h|h
      · rcases hCover ⟨h,hz.2⟩ with h'|h'
        · exact Or.inl ⟨h',h⟩
        · exact Or.inr (Or.inl ⟨h',h⟩)
      · exact Or.inr (Or.inr h)
    have hNo:((M∪N)\{β})∩(A∩B)=∅:=by
      apply eq_empty_iff_forall_notMem.2
      intro z hz
      have hzM:z∈M\{β}:=⟨hz.2.1.2,hz.1.2⟩
      rcases hz.2.2 with h|h
      · have he:z∈(M\{β})∩(U∩V):=⟨hzM,hz.2.1.1,h.1⟩
        rw[hDis] at he;exact he
      · have he:z=x:=mem_singleton_iff.1 (hMN ▸ (show z∈M∩N from ⟨hzM.1,h⟩))
        have hh:x∈(M\{β})∩(U∩V):=⟨hx',he ▸ hz.2.1.1,hxV⟩
        rw[hDis] at hh;exact hh
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC A B hA hB hAB hNo with h|h
    · exact Or.inl (fun z hz=>(h ⟨Or.inl hz.1,hz.2⟩).1)
    · right;intro z hz
      rcases h ⟨Or.inl hz.1,hz.2⟩ with h'|h'
      · exact h'.1
      · exact (mem_singleton_iff.1 (hMN ▸ (show z∈M∩N from ⟨hz.1,h'⟩))).symm ▸ hxV

/-- Closed physical beta-side window minus the beta point is
connected in the actual filled model. -/
theorem actual_beta_window_puncture_preconnected {d:ℕ}{hd:2≤d}{c β:ℂ}
    (hc:c∈multibrotSet d)(hβ:(0:ℝ)∈landingAngles d hd c β)
    (R:RaySector hd c)(hB:β∈R.reg):
    IsPreconnected ((closure R.reg∩filledJuliaSet d c)\{β}):=by
  let K:=filledJuliaSet d c
  let M:=closure R.reg∩K
  let N:=K\R.reg
  have hNC:IsPreconnected (K\{β}):=(actual_beta_noncut hd hc hβ (by simp[phaseAngle])).isPreconnected
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hRo:IsOpen R.reg:=(actual_closed_pair_line hd hc hAL hBL).1.isOpen_compl.connectedComponentIn
  have hKc:IsClosed K:=(isCompact_filledJuliaSet hd c).isClosed
  have hMc:IsClosed M:=isClosed_closure.inter hKc
  have hNc:IsClosed N:=hKc.sdiff hRo
  have hMN:M∩N={R.x}:=by
    rw[show M=(R.reg∩K)∪{R.x} from R.closed_filled hc,union_inter_distrib_right]
    have he:(R.reg∩K)∩N=∅:=by ext z;simp[N];tauto
    have hNe:R.x∉R.reg:=R.x_not_mem
    have hK:R.x∈K:=((R.closed_filled hc).symm ▸ (show R.x∈(R.reg∩filledJuliaSet d c)∪{R.x} from Or.inr (mem_singleton R.x))).2
    rw[he,empty_union,show {R.x}∩N={R.x} from inter_eq_left.mpr (singleton_subset_iff.2 ⟨hK,hNe⟩)]
  have hUnion:M∪N=K:=by
    ext z;constructor
    · rintro (h|h)
      · exact h.2
      · exact h.1
    · intro hz
      by_cases h:z∈R.reg
      · exact Or.inl ⟨subset_closure h,hz⟩
      · exact Or.inr ⟨hz,h⟩
    -- The reverse inclusion uses the first coordinate for N.
  have hC:IsPreconnected ((M∪N)\{β}):=hUnion.symm ▸ hNC
  exact actual_single_contact_puncture_preconnected hMc hNc hMN (fun h=>R.x_not_mem (h.symm ▸ hB))
    (fun h=>h.2 hB) hC

/-- The actual closed filled beta-side window chain has exact
one-return bijections and all finite iterated zero-bin branches. -/
theorem actual_closed_beta_windows_bijective {d:ℕ}{hd:2≤d}{c β:ℂ}
    (hc:c∈multibrotSet d)(hβ0:(0:ℝ)∈landingAngles d hd c β)(hβ:criticalIter d c β=β)
    (V:ℕ→RaySector hd c)(hAL:∀t,(V t).A<0)(hBL:∀t,0<(V t).B)
    (hA:∀t,(V (t+1)).A=(V t).A/(d:ℝ))(hB:∀t,(V (t+1)).B=(V t).B/(d:ℝ))
    (hβV:∀t,β∈(V t).reg)(hNo:∀t,(V t).x≠c)(hCf:∀t,c∉(V t).reg):
    let M:ℕ→Set ℂ:=fun t=>closure (V t).reg∩filledJuliaSet d c
    ∀s t:ℕ,BijOn ((criticalIter d c)^[s]) (M (t+s)) (M t):=by
  let g:=criticalIter d c
  let M:ℕ→Set ℂ:=fun t=>closure (V t).reg∩filledJuliaSet d c
  have hOne(t:ℕ):BijOn g (M (t+1)) (M t):=by
    have hne:(V t).x≠β:=fun h=>(V t).x_not_mem (h.symm ▸ hβV t)
    obtain ⟨x,hx,_,hL,hR,_,hBij⟩:=actual_zero_normalized_inverse_sector hd hc hβ hne (hNo t) hβ0
      (hAL t) (hBL t) (V t).B1 (V t).Al (V t).Bl (hβV t) (hCf t)
    have he:x=(V (t+1)).x:=tendsto_nhds_unique (show (V (t+1)).A∈landingAngles d hd c x from (hA t).symm ▸ hL) (V (t+1)).Al
    subst x
    have hBij':BijOn g (V (t+1)).reg (V t).reg:=by
      dsimp[RaySector.reg];rw[hA t,hB t];exact hBij
    obtain ⟨H,hH,hHU,hHx,hInv,hBack⟩:=actual_closed_filled_inverse_branch hd hc (V t).AB (V t).B1 (V t).Al (V t).Bl
      (V (t+1)).AB (V (t+1)).B1 (V (t+1)).Al (V (t+1)).Bl hx hBij'
    change BijOn H (M t) (M (t+1)) at hHU
    change ∀z∈M t,g (H z)=z at hInv
    change ∀z∈M (t+1),H (g z)=z at hBack
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨v,hv,rfl⟩:=hHU.surjOn hz
      rw[hInv _ hv];exact hv
    · intro z hz w hw he
      rw[←hBack _ hz,←hBack _ hw,he]
    · intro z hz
      exact ⟨H z,hHU.mapsTo hz,hInv _ hz⟩
  change ∀s t:ℕ,BijOn (g^[s]) (M (t+s)) (M t)
  intro s
  induction s with
  | zero=>intro t;simpa using (bijOn_id (M t))
  | succ s ih=>
    intro t
    rw[show t+(s+1)=t+s+1 by omega,iterate_succ]
    exact (ih t).comp (hOne (t+s))

/-- Transport the true compact closed normalized window into the
same original physical old phase, at absolute return p. Every
finite iterate is the genuine local hybrid conjugacy. The
punctured source material is connected and its image belongs to
the chosen old host, so it lies in ONE actual full inverse host
component, anchored by its marked zero-bin tip. -/
theorem actual_context_beta_window_inverse_host {d p q:ℕ}{hd:2≤d}{c a β:ℂ}
    (C:Context d p q hd c a)(hβ0:(0:ℝ)∈landingAngles d hd a β)(hβ:criticalIter d a β=β)
    (V:ℕ→RaySector hd a)(hAL:∀t,(V t).A<0)(hBL:∀t,0<(V t).B)
    (hA:∀t,(V (t+1)).A=(V t).A/(d:ℝ))(hB:∀t,(V (t+1)).B=(V t).B/(d:ℝ))
    (hβV:∀t,β∈(V t).reg)(hNo:∀t,(V t).x≠a)(hCf:∀t,a∉(V t).reg)
    (s:ℕ){Ω:Set ℂ}
    (hHost:(C.H.symm ''(closure (V 1).reg∩filledJuliaSet d a))\{C.H.symm β}⊆Ω):
    let M:=fun t=>C.H.symm ''(closure (V t).reg∩filledJuliaSet d a)
    let α:=C.H.symm β
    let F:=((criticalIter d c)^[p])^[s]
    let z₀:=C.H.symm (V (s+1)).x
    IsCompact (M (s+1))∧M (s+1)⊆C.K∧α∈M (s+1)∧
    BijOn F (M (s+1)) (M 1)∧F α=α∧
    IsPreconnected (M (s+1)\{α})∧z₀∈M (s+1)\{α}∧
    (M (s+1)\{α})⊆connectedComponentIn (F⁻¹'Ω) z₀:=by
  let g:=criticalIter d a
  let F₀:=((criticalIter d c)^[p])
  let F:=F₀^[s]
  let N:ℕ→Set ℂ:=fun t=>closure (V t).reg∩filledJuliaSet d a
  let M:ℕ→Set ℂ:=fun t=>C.H.symm ''N t
  let α:=C.H.symm β
  let z₀:=C.H.symm (V (s+1)).x
  have hNK(t:ℕ):N t⊆filledJuliaSet d a:=inter_subset_right
  have hMK(t:ℕ):M t⊆C.K:=by
    have he:C.H.symm ''filledJuliaSet d a=C.K:=by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨v,hv,he⟩:=C.Himg.symm ▸ hw
        rw[←he,C.H.symm_apply_apply];exact hv
      · intro hz;exact ⟨C.H z,C.Himg ▸ mem_image_of_mem _ hz,C.H.symm_apply_apply z⟩
    exact (image_mono (hNK t)).trans he.le
  have hNc(t:ℕ):IsCompact (N t):=(isCompact_filledJuliaSet hd a).inter_left isClosed_closure
  have hMc(t:ℕ):IsCompact (M t):=(hNc t).image C.H.symm.continuous
  have hβK:β∈filledJuliaSet d a:=periodicPoint_bounded_orbit ⟨one_pos,hβ⟩
  have hβN(t:ℕ):β∈N t:=⟨subset_closure (hβV t),hβK⟩
  have hαM(t:ℕ):α∈M t:=mem_image_of_mem _ (hβN t)
  have hNN:BijOn (g^[s]) (N (s+1)) (N 1):=by
    simpa only[N,Nat.add_comm 1 s] using actual_closed_beta_windows_bijective C.ha hβ0 hβ V hAL hBL hA hB hβV hNo hCf s 1
  obtain ⟨U,hU,hKU,hConj⟩:=actual_context_finite_conjugacy C s
  have hF(z:ℂ)(hz:z∈C.K):C.H (F z)=g^[s] (C.H z):=hConj z (hKU hz) s le_rfl
  have hEquiv(t:ℕ)(z:ℂ):z∈M t↔C.H z∈N t:=by
    constructor
    · rintro ⟨w,hw,rfl⟩;simpa using hw
    · intro h;exact ⟨C.H z,h,C.H.symm_apply_apply z⟩
  have hBij:BijOn F (M (s+1)) (M 1):=by
    refine ⟨?_,?_,?_⟩
    · intro z hz;apply (hEquiv _ _).2;rw[hF _ (hMK _ hz)]
      exact hNN.mapsTo ((hEquiv _ _).1 hz)
    · intro z hz w hw he
      apply C.H.injective
      apply hNN.injOn ((hEquiv _ _).1 hz) ((hEquiv _ _).1 hw)
      rw[←hF _ (hMK _ hz),←hF _ (hMK _ hw),he]
    · intro z hz
      obtain ⟨w,hw,he⟩:=hNN.surjOn ((hEquiv _ _).1 hz)
      refine ⟨C.H.symm w,mem_image_of_mem _ hw,?_⟩
      apply C.H.injective
      rw[hF _ (hMK _ (mem_image_of_mem _ hw)),C.H.apply_symm_apply,he]
  have hFix:F α=α:=by
    apply C.H.injective
    rw[hF _ (hMK _ (hαM (s+1)))]
    change g^[s] (C.H (C.H.symm β))=C.H (C.H.symm β)
    rw[C.H.apply_symm_apply]
    exact Function.iterate_fixed hβ _
  have hPunc: IsPreconnected (M (s+1)\{α}):=by
    have hh:IsPreconnected (N (s+1)\{β}):=actual_beta_window_puncture_preconnected C.ha hβ0 (V (s+1)) (hβV (s+1))
    change IsPreconnected ((C.H.symm ''N (s+1))\{C.H.symm β})
    rw[←image_singleton,←Set.image_sdiff C.H.symm.injective]
    exact C.H.symm.isPreconnected_image.mpr hh
  have hzN:(V (s+1)).x∈N (s+1):=by
    change (V (s+1)).x∈closure (V (s+1)).reg∩filledJuliaSet d a
    rw[(V (s+1)).closed_filled C.ha];exact Or.inr (mem_singleton _)
  have hzM:z₀∈M (s+1)\{α}:=⟨mem_image_of_mem _ hzN,fun he=>(V (s+1)).x_not_mem ((C.H.symm.injective he).symm ▸ hβV (s+1))⟩
  have hPre:M (s+1)\{α}⊆F⁻¹'Ω:=by
    intro z hz
    have h:F z∈M 1\{α}:=⟨hBij.mapsTo hz.1,fun he=>hz.2 (hBij.injOn hz.1 (hαM _) (he.trans hFix.symm))⟩
    exact hHost h
  exact ⟨hMc _,hMK _,hαM _,hBij,hFix,hPunc,hzM,hPunc.subset_connectedComponentIn hzM hPre⟩

end GeneralMultibrot.ActualDLBetaWindowHost
