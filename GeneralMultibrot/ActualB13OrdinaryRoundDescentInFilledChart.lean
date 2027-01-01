/- Source-only. The literal ordinary radial end of a bounded B10
round-hole path can be replaced, AS A PROPER HOMOTOPY CLASS ONLY,
by a path having an actual normalized filled-chart lift down to
the finite-prefix puncture. The open connected cap-host component
may be chosen arbitrarily thin; no uniform collar claim and no
metric bound on this replacement path are made. -/
module
public import GeneralMultibrot.ActualB13TerminalOrdinaryRoundClass
public import GeneralMultibrot.ActualB13FilledAnnularHostPin
public import GeneralMultibrot.ActualB13FiniteAvoidingTerminalPath
public import GeneralMultibrot.ActualFilledNormalizedRingLink
public import GeneralMultibrot.ActualB8OrdinaryPhysicalLow
@[expose] public section
noncomputable section
open GeneralMultibrot.CanonicalQuadCore (S)
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 8500000
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_ordinary_round_descent_in_filled_chart
    {Y K Ω P:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hP:P.Finite)
    {g:ℂ→ℂ}(hΩ:IsOpen Ω)(hKO:K⊆Ω)
    (hgc:ContinuousOn g Ω)(hgm:MapsTo g Ω 𝔻)
    (hPhys:∀z∈Ω,A.Q (D.φ (g z))=z)
    (hCap:∀z∈K,g z=D.ψ (A.H z))
    {θ s R:ℝ}(hs:0<s)(hsθ:s<θ)(hR:1<R)(hsR:Real.exp (2*π*s)<R)
    {L:ℂ→ℂ}(hLd:DifferentiableOn ℂ L (S θ))(hLm:MapsTo L (S θ) (S A.h))
    (hLproj:∀z∈S θ,A.P (L z)=ordinaryPx A.φ z)
    (hLlow:∀ε>0,∃δ>0,∀z∈S θ,z.im<δ→(L z).im<ε)
    {x:ℂ}(hx:x∈K)(hxP:x∈P)(hOnly:roundInside K A.θ R∩P⊆{x})
    {η:ℝ→ℂ}(H:LandedPath (roundInside K A.θ R\{x}) (ordinaryPx A.φ ((s:ℂ)*I)) x η):
    ∃ζ:ℝ→ℂ,
      ContinuousOn ζ I₁∧MapsTo ζ I₁ 𝔻∧
      ζ 0=D.ψ (A.J (annularExp (-I*L ((s:ℂ)*I))))∧ζ 1=D.ψ (A.H x)∧
      LandedPath Pᶜ (ordinaryPx A.φ ((s:ℂ)*I)) x ((A.Q∘D.φ)∘ζ)∧
      Lnd Pᶜ η ((A.Q∘D.φ)∘ζ):=by
  let U:=roundInside K A.θ R
  let W:=connectedComponentIn (Ω∩U) x
  have hU:IsOpen U:=actual_round_inside_open hK A.ext hR
  have hW:IsOpen W:=(hΩ.inter hU).connectedComponentIn
  have hKW:K⊆W:=hKc.subset_connectedComponentIn hx (fun _ hz=>⟨hKO hz,Or.inl hz⟩)
  have hWΩ:W⊆Ω:=(connectedComponentIn_subset (Ω∩U) x).trans inter_subset_left
  have hWU:W⊆U:=(connectedComponentIn_subset (Ω∩U) x).trans inter_subset_right
  obtain ⟨ε,hε,hPin⟩:=actual_filled_low_annulus_matches_host_section A D hW hKW
    (hgc.mono hWΩ) (hgm.mono_left hWΩ) (fun z hz=>hPhys z (hWΩ hz)) hCap
  obtain ⟨δ,hδ,hLow⟩:=hLlow ε hε
  let τ:=min (s/2) (δ/2)
  have hτ:0<τ:=lt_min (half_pos hs) (half_pos hδ)
  have hτs:τ<s:=(min_le_left _ _).trans_lt (half_lt_self hs)
  have hτδ:τ<δ:=(min_le_right _ _).trans_lt (half_lt_self hδ)
  let v:ℝ→ℂ:=fun t=>(((1-t)*s+t*τ:ℝ):ℂ)*I
  have hvC:Continuous v:=by dsimp[v];fun_prop
  have hv0:v 0=(s:ℂ)*I:=by simp[v]
  have hv1:v 1=(τ:ℂ)*I:=by simp[v]
  have hvIm(t:ℝ)(ht:t∈I₁):τ≤(v t).im∧(v t).im≤s:=by
    have hIm:(v t).im=(1-t)*s+t*τ:=by simp[v,mul_im]
    rw[hIm]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hτs.le),
      mul_nonneg ht.1 (sub_nonneg.2 hτs.le)]
  have hvM:MapsTo v I₁ (S θ):=fun t ht=>⟨hτ.trans_le (hvIm t ht).1,(hvIm t ht).2.trans_lt hsθ⟩
  let z₁:ℝ→ℂ:=fun t=>A.J (annularExp (-I*L (v t)))
  let ζ₁:ℝ→ℂ:=D.ψ∘z₁
  let γ₁:ℝ→ℂ:=ordinaryPx A.φ∘v
  have hArg:MapsTo (fun t:ℝ=>annularExp (-I*L (v t))) I₁ (roundAnnulus A.h):=
    fun t ht=>annularExp_maps (rotate_to_vertical (hLm (hvM ht)))
  have hz₁M:MapsTo z₁ I₁ (A.D\A.C):=A.Jbij.mapsTo.comp hArg
  have hz₁C:ContinuousOn z₁ I₁:=A.Jdiff.continuousOn.comp
    ((show Continuous annularExp by unfold annularExp;fun_prop).comp_continuousOn (continuousOn_const.mul (hLd.continuousOn.comp hvC.continuousOn hvM))) hArg
  have hζ₁C:ContinuousOn ζ₁ I₁:=D.ψd.continuousOn.comp hz₁C (hz₁M.mono_right sdiff_subset)
  have hζ₁M:MapsTo ζ₁ I₁ 𝔻:=D.ψb.mapsTo.comp (hz₁M.mono_right sdiff_subset)
  have hζ₁P:∀t∈I₁,A.Q (D.φ (ζ₁ t))=γ₁ t:=by
    intro t ht
    change A.Q (D.φ (D.ψ (A.J (annularExp (-I*L (v t))))))=ordinaryPx A.φ (v t)
    rw[D.left _ (hz₁M ht).1,A.Jproj _ (rotate_to_vertical (hLm (hvM ht))),
      show I*(-I*L (v t))=L (v t) by rw[←mul_assoc,mul_neg,←pow_two,I_sq];ring,hLproj _ (hvM ht)]
  have hγ₁C:ContinuousOn γ₁ I₁:=(A.Qdiff.continuousOn.comp
    (D.φd.continuousOn.comp hζ₁C hζ₁M) (D.φb.mapsTo.comp hζ₁M)).congr (fun t ht=>(hζ₁P t ht).symm)
  have hγ₁Off:∀t∈I₁,γ₁ t∉K:=by
    intro t ht
    apply A.ext.phi_maps
    change 1<‖exp (-2*(π:ℂ)*I*(v t))‖
    rw[ordinaryPx_norm_arg]
    exact Real.one_lt_exp_iff.2 (by positivity [(hvM ht).1])
  have hγ₁U:MapsTo γ₁ I₁ (U\{x}):=by
    intro t ht
    have hOff:=hγ₁Off t ht
    have hN:‖A.θ (γ₁ t)‖<R:=by
      rw[show γ₁ t=ordinaryPx A.φ (v t) from rfl,ordinaryPx_theta_norm A.ext (hvM ht).1]
      apply lt_of_le_of_lt _ hsR
      apply Real.exp_le_exp.2
      exact mul_le_mul_of_nonneg_left (hvIm t ht).2 Real.two_pi_pos.le
    exact ⟨Or.inr ⟨hOff,hN⟩,fun he=>hOff (by rw[mem_singleton_iff.1 he];exact hx)⟩
  have hwP:γ₁ 1∈W:=by
    have hZi: v 1∈S θ:=hvM oI
    have hZiδ:(v 1).im<δ:=by rw[hv1];simpa using hτδ
    have hp:=hPin (-I*L (v 1)) (rotate_to_vertical (hLm hZi))
      (by simpa[mul_re] using hLow _ hZi hZiδ)
    rw[←hζ₁P 1 oI]
    have H:=D.left _ (hz₁M oI).1
    change A.Q (D.φ (D.ψ (z₁ 1)))∈W
    rw[H]
    exact hp.1
  have hJoin:ζ₁ 1=g (γ₁ 1):=by
    have hZi:v 1∈S θ:=hvM oI
    have hZiδ:(v 1).im<δ:=by rw[hv1];simpa using hτδ
    have hp:=hPin (-I*L (v 1)) (rotate_to_vertical (hLm hZi))
      (by simpa[mul_re] using hLow _ hZi hZiδ)
    rw[←hζ₁P 1 oI]
    change D.ψ (z₁ 1)=g (A.Q (D.φ (D.ψ (z₁ 1))))
    rw[D.left _ (hz₁M oI).1]
    exact hp.2.symm
  have hwSafe:γ₁ 1∉P:=by
    intro h
    exact (hγ₁U oI).2 (hOnly ⟨(hγ₁U oI).1,h⟩)
  obtain ⟨γ₂,hγ₂,hγ₂W⟩:=actual_open_finite_avoiding_terminal_path hW
    isPreconnected_connectedComponentIn hP ⟨hwP,hwSafe⟩ (hKW hx)
  let ζ₂:=g∘γ₂
  have hζ₂M:MapsTo ζ₂ I₁ 𝔻:=hgm.comp (hγ₂W.mono_right hWΩ)
  have hζ₂C:ContinuousOn ζ₂ I₁:=hgc.comp hγ₂.1 (hγ₂W.mono_right hWΩ)
  have hζ₂P:∀t∈I₁,A.Q (D.φ (ζ₂ t))=γ₂ t:=fun t ht=>hPhys _ (hWΩ (hγ₂W ht))
  have hζJoin:ζ₁ 1=ζ₂ 0:=by change ζ₁ 1=g (γ₂ 0);rw[hγ₂.2.2.1];exact hJoin
  let ζ:=ActualB13LandedPathClass.join ζ₁ ζ₂
  let γ:=ActualB13LandedPathClass.join γ₁ γ₂
  have hγ₂x:MapsTo γ₂ I₀ (U\{x}):=by
    intro t ht
    refine ⟨hWU (hγ₂W (landed_sub ht)),?_⟩
    intro hx'
    exact (hγ₂.2.1 ht).2 (by rw[mem_singleton_iff.1 hx'];exact hxP)
  have hγP:LandedPath (U\{x}) (ordinaryPx A.φ ((s:ℂ)*I)) x γ:=by
    have hC:=join_continuous hγ₁C hγ₂.1 hγ₂.2.2.1.symm
    refine ⟨hC,?_,by unfold γ;rw[join_zero];simp[γ₁,hv0],by unfold γ;rw[join_one,hγ₂.2.2.2]⟩
    intro t ht
    dsimp[γ,ActualB13LandedPathClass.join]
    split_ifs with h
    · exact hγ₁U ⟨by linarith[ht.1],by linarith⟩
    · exact hγ₂x ⟨by linarith,by linarith[ht.2]⟩
  have hEq:EqOn ((A.Q∘D.φ)∘ζ) γ I₁:=by
    intro t ht
    change A.Q (D.φ (ActualB13LandedPathClass.join ζ₁ ζ₂ t))=
      ActualB13LandedPathClass.join γ₁ γ₂ t
    unfold ActualB13LandedPathClass.join
    split_ifs with e
    · exact hζ₁P _ ⟨by linarith[ht.1],by linarith⟩
    · exact hζ₂P _ ⟨by linarith,by linarith[ht.2]⟩
  have hClass:=actual_terminal_ordinary_round_class hK hKc A.ext hR hx hOnly H hγP
  have hFinal:=hClass.congr (fun _ _=>rfl) (fun t ht=>(hEq ht).symm)
  refine ⟨ζ,join_continuous hζ₁C hζ₂C hζJoin,?_,?_,?_,?_,hFinal⟩
  · intro t ht
    dsimp[ζ,ActualB13LandedPathClass.join]
    split_ifs with e
    · exact hζ₁M ⟨by linarith[ht.1],by linarith⟩
    · exact hζ₂M ⟨by linarith,by linarith[ht.2]⟩
  · unfold ζ;rw[join_zero]
    simp[ζ₁,z₁,hv0]
  · unfold ζ;rw[join_one]
    change g (γ₂ 1)=D.ψ (A.H x)
    rw[hγ₂.2.2.2,hCap x hx]
  · exact ⟨hFinal.right_path.1,hFinal.right_path.2.1,
      hFinal.right_path.2.2.1.trans H.2.2.1,hFinal.right_path.2.2.2.trans H.2.2.2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
