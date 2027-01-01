/- Actual marked finite-loop ⇒ honest annular strip around the
full physical continuum, using the genuine universal plane cover and
its actual peripheral deck transformation. We do not assume the loop
length is controlled; the explicit physical loop must be supplied. -/
module
public import GeneralMultibrot.UnboundedPLYLoopMetric
public import GeneralMultibrot.UnboundedPLYExterior
public import GeneralMultibrot.CanonicalStripFinite
public import GeneralMultibrot.UnboundedPlaneCover

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.CanonicalDeckStrip (Kind Eqv ToLeft CollarDeck exists_collar_deck exists_strip strip_left vertical vertical_middle vertical_open)
namespace GeneralMultibrot.UnboundedPLYActualAnnulus
set_option maxHeartbeats 1600000

/-- Positive actual peripheral homotopy class, using sufficiently low
actual exterior circles. Homotopy is in the complement of all omitted sets,
not a homology or mere winding-number condition. -/
def MarkedLoop (Y:Set ℂ) (φ:ℂ→ℂ) (γ:ℝ→ℂ):Prop:=
  ∃ ρ:ℝ,0<ρ ∧ ∀ r∈Ioo 0 ρ,FreeHtpy Y (fun t:ℝ=>φ (exp ((r:ℂ)+2*π*(t:ℂ)*I))) γ

/-- Piecewise smooth, genuinely homotopic short physical loop ⇒ genuine
annular strip of width π/L. The only length loss is the explicit factor 2π
relative to Jaswal's choice (all degree-fixed constants may absorb it). -/
theorem actual_annulus_from_marked_loop {K E V:Set ℂ} {φ Θ:ℂ→ℂ}
    (hK:IsCompact K) (hKn:K.Nontrivial) (X:Ext K φ Θ)
    (hE:E.Finite) (hKE:Disjoint K E) (hV:IsOpen V) (hKV:K⊆V)
    {L:ℝ} (hL:0<L) {γ:ℝ→ℂ} (hγ:PwSmooth γ)
    (hMark:MarkedLoop (K∪E)ᶜ φ γ) (hLen:len (K∪E)ᶜ γ≤ENNReal.ofReal L) :
    ∃ q g:ℂ→ℂ,UnboundedPLYHarnack.Annulus K E V Θ q g (π/L) := by
  let Y:=(K∪E)ᶜ
  have hY:IsOpen Y:=(hK.isClosed.union hE.isClosed).isOpen_compl
  obtain ⟨r₀,hr₀,hMark₀⟩ := hMark
  obtain ⟨r₁,hr₁,hFront⟩ := X.far hE.isClosed.isOpen_compl (fun z hz he=>hKE.notMem_of_mem_left hz he)
  let ρ:=min r₀ r₁
  have hρ:0<ρ:=lt_min hr₀ hr₁
  let g₀:=fun ζ:ℂ=>φ (exp ζ)
  have hgm : MapsTo g₀ (vertical ρ) Y:=by
    intro ζ hζ
    have hZ:1<‖exp ζ‖:=by rw [Complex.norm_exp,Real.one_lt_exp_iff];exact hζ.1
    refine fun h=>h.elim (X.φ_notMem _ hZ) ?_
    exact hFront _ hZ (by rw [Complex.norm_exp,Real.exp_lt_exp];exact hζ.2.trans_le (min_le_right _ _))
  have hgd : DifferentiableOn ℂ g₀ (vertical ρ):=X.φ_diff.comp differentiable_exp.differentiableOn
    (fun ζ hζ=>by rw [mem_ofPred_eq,Complex.norm_exp,Real.one_lt_exp_iff];exact hζ.1)
  have hgp : ∀ ζ∈vertical ρ,g₀ (ζ+2*π*I)=g₀ ζ:=by intro ζ _;dsimp [g₀];rw [exp_add,exp_two_pi_mul_I,mul_one]
  have hθd : DifferentiableOn ℂ Θ Y:=(X.Θ_diff hK.isClosed).mono (fun z hz hk=>hz (Or.inl hk))
  have hθN : ∀ z∈Y,1<‖Θ z‖:=fun z hz=>X.Θ_norm z (fun hk=>hz (Or.inl hk))
  have hθg : ∀ ζ∈vertical ρ,Θ (g₀ ζ)=exp ζ:=fun ζ hζ=>X.Θ_φ _ (by rw [Complex.norm_exp,Real.one_lt_exp_iff];exact hζ.1)
  let ζ₀:ℂ:=((ρ/2:ℝ):ℂ)
  have hζ₀:ζ₀∈vertical ρ:=vertical_middle hρ
  obtain ⟨u,hu,v,hv,huv⟩:=hKn
  obtain ⟨P,A,hP0⟩ := UnboundedPlaneCover.actual_plane_diskcover hY
    (u:=u) (v:=v) (a:=g₀ ζ₀) (fun h=>h (Or.inl hu)) (fun h=>h (Or.inl hv)) huv (hgm hζ₀)
  have U:Univ Y P:=⟨A.diff,A.maps,A.der,A.lift⟩
  obtain ⟨T,T',Φ,D⟩:=exists_collar_deck hY A hρ hgd hgm hgp hθd.continuousOn
    (fun z hz=>norm_pos_iff.mp (one_pos.trans (hθN z hz))) hθg (a:=0) (mem_ball_self one_pos) hP0
  obtain ⟨J,hJ,χ,ξ,χd,χm,ξd,ξm,hχξ,hξχ,hχT⟩:=exists_strip D.aut D.nofixed
  let q:=P∘χ
  let Ψ:=ξ∘Φ
  have hS:IsOpen (re ⁻¹' J:Set ℂ):=hJ.isOpen.preimage continuous_re
  have hqd:DifferentiableOn ℂ q (re⁻¹' J):=A.diff.comp χd χm
  have hqm:MapsTo q (re⁻¹' J) Y:=A.maps.comp χm
  have hqp:∀ s:ℂ,s.re∈J→q (s+2*π*I)=q s:=fun s hs=>by
    change P (χ (s+2*π*I))=P (χ s)
    rw [hχT s hs,D.deckT _ (χm hs)]
  have hΨd:DifferentiableOn ℂ Ψ (vertical ρ):=ξd.comp D.liftDiff D.maps
  have hΨm:MapsTo Ψ (vertical ρ) (re⁻¹' J):=ξm.comp D.maps
  have hqΨ:∀ ζ∈vertical ρ,q (Ψ ζ)=g₀ ζ:=fun ζ hz=>by
    change P (χ (ξ (Φ ζ)))=g₀ ζ
    rw [hξχ _ (D.maps hz),D.lift ζ hz]
  have hΨder:∀ ζ∈vertical ρ,deriv Ψ ζ≠0:=by
    intro ζ hz hn
    have hG:deriv g₀ ζ≠0:=by
      have hZ:1<‖exp ζ‖:=by rw [Complex.norm_exp,Real.one_lt_exp_iff];exact hz.1
      have h := (X.φ_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hZ)).hasDerivAt.comp ζ (hasDerivAt_exp ζ)
      change deriv (φ∘exp) ζ≠0
      rw [h.deriv];exact mul_ne_zero (X.toExteriorPair.phi_der _ hZ) (exp_ne_zero _)
    have h := (hqd.differentiableAt (hS.mem_nhds (hΨm hz))).hasDerivAt.comp ζ
      (hΨd.differentiableAt ((vertical_open ρ).mem_nhds hz)).hasDerivAt
    have he := h.congr_of_eventuallyEq (by filter_upwards [(vertical_open ρ).mem_nhds hz] with z hz' using (hqΨ z hz').symm)
    have h' := he.unique (hgd.differentiableAt ((vertical_open ρ).mem_nhds hz)).hasDerivAt
    rw [hn,mul_zero] at h'
    exact hG h'.symm
  have hξT:∀ z∈ball (0:ℂ) 1,ξ (T z)=ξ z+2*π*I:=by
    intro z hz
    have h:=hχT (ξ z) (ξm hz)
    rw [hξχ z hz] at h
    have he:ξ z+2*π*I∈re⁻¹' J:=by change (ξ z+2*π*I).re∈J;simpa using ξm hz
    rw [←h,hχξ _ he]
  have H:Eqv J ρ Ψ:=by
    refine ⟨hρ,hJ.isOpen,hJ.ordConnected,hΨd.continuousOn,hΨm,?_,?_⟩
    · intro ζ hz N hN
      have h:=(hΨd.analyticAt ((vertical_open ρ).mem_nhds hz)).hasStrictDerivAt
      rw [←h.map_nhds_eq (hΨder ζ hz)];exact image_mem_map hN
    · intro ζ hz;change ξ (Φ (ζ+2*π*I))=ξ (Φ ζ)+2*π*I;rw [D.eqv ζ hz,hξT _ (D.maps hz)]
  obtain ⟨hJpos,hLeft,g,hgd0,hge,hgw⟩:=strip_left hθd hθN hJ hqd hqm hqp H
    (fun ζ hz=>by rw [hqΨ ζ hz,hθg ζ hz])
  -- The actual loop carries exactly the peripheral deck translation.
  let δ₀:=fun t:ℝ=>Φ (ζ₀+2*π*(t:ℂ)*I)
  have hpath : ∀ t:ℝ,ζ₀+2*π*(t:ℂ)*I∈vertical ρ:=fun t=>by simpa [vertical] using hζ₀
  have hδ₀c:ContinuousOn δ₀ (Icc 0 1):=D.liftDiff.continuousOn.comp (by fun_prop) fun t _=>hpath t
  have hδ₀m:∀ t∈Icc (0:ℝ) 1,‖δ₀ t‖<1:=fun t _=>mem_ball_zero_iff.mp (D.maps (hpath t))
  have hδ₀P:∀ t∈Icc (0:ℝ) 1,P (δ₀ t)=φ (exp ((ρ/2:ℝ)+2*π*(t:ℂ)*I)):=fun t _=>D.lift _ (hpath t)
  have hδ₀Turn:δ₀ 1=T (δ₀ 0):=by dsimp [δ₀];simp only [ofReal_one,ofReal_zero,mul_one,mul_zero,zero_mul,add_zero];exact D.eqv _ hζ₀
  have hr : ρ/2∈Ioo 0 r₀:=⟨half_pos hρ,by have :=min_le_left r₀ r₁;linarith⟩
  obtain ⟨δ,hδc,hδm,hδP,hδTurn⟩ := (hMark₀ (ρ/2) hr).deck U hY
    D.aut.diff.continuousOn D.aut.maps D.deckT hδ₀c hδ₀m hδ₀P hδ₀Turn
  have hWidth:UnboundedPLYHarnack.vstrip (π/L)⊆re⁻¹' J:=by
    rcases hJ with ⟨B,hB,rfl⟩|rfl|rfl
    · have ht:ξ (δ 1)=ξ (δ 0)+2*π*I:=by rw [hδTurn,hξT _ (mem_ball_zero_iff.mpr (hδm 0 (by norm_num)))]
      have hBL:=strip_width_of_marked_lift U hY hB hL ξd (fun z hz=>ξm hz) ⟨hγ.1,hγ.2⟩ hδc hδm hδP ht hLen
      exact fun s hs=>⟨hs.1,hs.2.trans_le hBL⟩
    · exact fun s hs=>hs.1
    · have hbad:=hJpos (show (-1:ℝ)∈Iio 0 by norm_num)
      exact False.elim (by linarith [show 0<(-1:ℝ) from hbad])
  refine ⟨q,g,⟨div_pos Real.pi_pos hL,hqd.mono hWidth,fun s hs=>hqm (hWidth hs),?_,
    hgd0.continuousOn.mono hWidth,fun s hs=>hge s (hWidth hs),fun s hs=>by push_cast;exact hgw s (hWidth hs)⟩⟩
  intro η hη
  obtain ⟨r,hr,hFar⟩:=X.far hV hKV
  let e:=min ρ (min η r)
  have he:0<e:=lt_min hρ (lt_min hη hr)
  obtain ⟨a,ha,hCov⟩:=H.cover hLeft he
  have ha0:0<a:=hJpos ha
  refine ⟨a,ha0,fun s hs hsa=>?_⟩
  obtain ⟨ζ,hζ,hζs⟩:=hCov s (hWidth hs) hsa
  have hζρ:ζ∈vertical ρ:=⟨hζ.1,hζ.2.trans_le (min_le_left _ _)⟩
  have hqs:q s=g₀ ζ:=hζs ▸ hqΨ ζ hζρ
  have hZ:1<‖exp ζ‖:=by rw [Complex.norm_exp,Real.one_lt_exp_iff];exact hζ.1
  refine ⟨hqs.symm ▸ hFar _ hZ (by rw [Complex.norm_exp,Real.exp_lt_exp];exact hζ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))),?_⟩
  rw [hqs,hθg ζ hζρ,Complex.norm_exp]
  exact Real.exp_le_exp.2 (hζ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))

end GeneralMultibrot.UnboundedPLYActualAnnulus
