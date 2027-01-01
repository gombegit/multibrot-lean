/- True pointwise moving-label limit on a COMMON Tan slice via actual
mating competitors on every subsequence. The two external maps are
compared on their literal exteriors, then actual hybrid QC + unique
critical return remove only finite normalized rotations. No pointwise
agreement is an input. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingProjectorExteriorOnlyComparison
public import GeneralMultibrot.ActualPrimitiveMatingProjectorSingleMark
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingProjectorExteriorOnlyComparison
open GeneralMultibrot.ActualPrimitiveMatingProjectorSingleMark
namespace GeneralMultibrot.ActualPrimitiveMovingLabelPointwiseComparison
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_moving_label_pointwise_from_mates
    {d:ℕ}(hd:2≤d){W:Set ℂ}(hW:IsOpen W)(hW0:(0:ℂ)∈W)
    {y:ℂ}{a:ℕ→ℂ}(ha:∀j,a j∈multibrotSet d)
    (H Hq Φ Ly:ℂ≃ₜℂ){s h:ℝ}(hsh:s<h)
    (hLy:∀z,Ly (Hq z)=Φ (H z))
    (hLyHol:DifferentiableOn ℂ Ly (Hq '' {z|s<greenPotential d y z}))
    (Cinv:ℕ→ℂ→ℂ)
    (hHeight:∀j z,s<greenPotential d (a j) z→s<greenPotential d y (Cinv j z))
    (J:ℕ→ℂ≃ₜℂ)(βJ:ℕ→BeltramiCoeff)(Lj:ℕ→ℂ→ℂ)
    (hJ:∀j,IsQCAnalytic (J j) (βJ j))(hJ0:∀j,J j 0=0)
    (hJy:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (a j)→DifferentiableAt ℂ (J j) z)
    (hJHol:∀j,DifferentiableOn ℂ (conjugateIter d (a j) (J j))
       (J j '' {z|greenPotential d (a j) z<h}))
    (hJNorm:∀j,Nrm d (conjugateIter d (a j) (J j)))
    (hLj:∀j z,s<greenPotential d (a j) z→Lj j (J j z)=Φ (H (Cinv j z)))
    (hLjHol:∀j,DifferentiableOn ℂ (Lj j) (J j '' {z|s<greenPotential d (a j) z}))
    (hLjInj:∀j,InjOn (Lj j) (J j '' {z|s<greenPotential d (a j) z}))
    (g:ℕ→Tan d W)(p:Tan d W)
    (hg:∀j,EqOn (fn (g j)) (conjugateIter d (a j) (J j)) (closure W)):
    ∃ε>0,
      (∀(φ:ℕ→ℕ),StrictMono φ→
       ∃ψ:ℕ→ℕ,StrictMono ψ∧∃R:ℕ→ℂ≃ₜℂ,∃βR:ℕ→BeltramiCoeff,
       ∃Iinv:ℕ→ℂ→ℂ,∃f:ℕ→Tan d W,
        Tendsto f atTop (𝓝 p)∧
        (∀j,IsQCAnalytic (R j) (βR j))∧(∀j,R j 0=0)∧
        (∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (a (φ (ψ j)))→DifferentiableAt ℂ (R j) z)∧
        (∀j,DifferentiableOn ℂ (conjugateIter d (a (φ (ψ j))) (R j))
          (R j '' {z|greenPotential d (a (φ (ψ j))) z<h}))∧
        (∀j,Nrm d (conjugateIter d (a (φ (ψ j))) (R j)))∧
        (∀j z,s<greenPotential d (a (φ (ψ j))) z→Iinv j (R j z)=Hq (Cinv (φ (ψ j)) z))∧
        (∀j,DifferentiableOn ℂ (Iinv j) (R j '' {z|s<greenPotential d (a (φ (ψ j))) z}))∧
        (∀j,EqOn (fn (f j)) (conjugateIter d (a (φ (ψ j))) (R j)) (closure W))∧
        (∃mark:ℂ,mark≠0∧∀ᶠ j in atTop,‖J (φ (ψ j)) mark/R j mark-1‖<ε))→
      Tendsto g atTop (𝓝 p):=by
  obtain ⟨ε,hε,hMark⟩:=actual_mating_projector_single_mark hd
  refine ⟨ε,hε,?_⟩
  intro hMates
  by_contra hn
  rw[Metric.tendsto_nhds] at hn
  push_neg at hn
  obtain ⟨δ,hδ,hFreq⟩:=hn
  obtain ⟨φ,hφ,hBad⟩:=extraction_of_frequently_atTop hFreq
  obtain ⟨ψ,hψ,R,βR,Iinv,f,hf,hR,hR0,hRy,hRHol,hRNorm,
    hInv,hInvHol,hfEq,mark,hmark,hNear⟩:=hMates φ hφ
  have hEq:∀ᶠ j in atTop,R j=J (φ (ψ j)):=by
    filter_upwards[hNear] with j hj
    have hExt:=actual_mating_projector_exterior_only_comparison hd
      (hHeight (φ (ψ j))) (hInv j) (hInvHol j) hLy (hLj (φ (ψ j)))
      hLyHol (hLjHol (φ (ψ j))) (hLjInj (φ (ψ j)))
    exact hMark (ha (φ (ψ j))) (hR j) (hJ _) (hR0 j) (hJ0 _)
      (hRy j) (hJy _) hsh (hRHol j) (hJHol _) hExt (hRNorm j) (hJNorm _) hmark hj
  have hTan:∀ᶠ j in atTop,g (φ (ψ j))=f j:=by
    filter_upwards[hEq] with j hj
    apply Subtype.ext
    ext z
    have he:fn (g (φ (ψ j))) z=fn (f j) z:=by
      rw[hg _ z.2,hfEq _ z.2,hj]
    rw[fn_of _ z.2,fn_of _ z.2] at he
    exact add_right_cancel he
  have hLimit:Tendsto (fun j=>g (φ (ψ j))) atTop (𝓝 p):=hf.congr' (hTan.mono fun _ h=>h.symm)
  obtain ⟨j,hj⟩:=((Metric.tendsto_nhds.1 hLimit δ hδ)).exists
  exact not_lt_of_ge (hBad (ψ j)) hj

theorem actual_moving_label_pointwise_from_mates_of_isolation
    {d:ℕ}(hd:2≤d){ε:ℝ}(hε:0<ε)(hIso:∀«λ»:ℂ,«λ»^(d-1)=1→‖«λ»-1‖<ε→«λ»=1){W:Set ℂ}(hW:IsOpen W)(hW0:(0:ℂ)∈W)
    {y:ℂ}{a:ℕ→ℂ}(ha:∀j,a j∈multibrotSet d)
    (H Hq Φ Ly:ℂ≃ₜℂ){s h:ℝ}(hsh:s<h)
    (hLy:∀z,Ly (Hq z)=Φ (H z))
    (hLyHol:DifferentiableOn ℂ Ly (Hq '' {z|s<greenPotential d y z}))
    (Cinv:ℕ→ℂ→ℂ)
    (hHeight:∀j z,s<greenPotential d (a j) z→s<greenPotential d y (Cinv j z))
    (J:ℕ→ℂ≃ₜℂ)(βJ:ℕ→BeltramiCoeff)(Lj:ℕ→ℂ→ℂ)
    (hJ:∀j,IsQCAnalytic (J j) (βJ j))(hJ0:∀j,J j 0=0)
    (hJy:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (a j)→DifferentiableAt ℂ (J j) z)
    (hJHol:∀j,DifferentiableOn ℂ (conjugateIter d (a j) (J j))
       (J j '' {z|greenPotential d (a j) z<h}))
    (hJNorm:∀j,Nrm d (conjugateIter d (a j) (J j)))
    (hLj:∀j z,s<greenPotential d (a j) z→Lj j (J j z)=Φ (H (Cinv j z)))
    (hLjHol:∀j,DifferentiableOn ℂ (Lj j) (J j '' {z|s<greenPotential d (a j) z}))
    (hLjInj:∀j,InjOn (Lj j) (J j '' {z|s<greenPotential d (a j) z}))
    (g:ℕ→Tan d W)(p:Tan d W)
    (hg:∀j,EqOn (fn (g j)) (conjugateIter d (a j) (J j)) (closure W)):
    (∀(φ:ℕ→ℕ),StrictMono φ→
       ∃ψ:ℕ→ℕ,StrictMono ψ∧∃R:ℕ→ℂ≃ₜℂ,∃βR:ℕ→BeltramiCoeff,
       ∃Iinv:ℕ→ℂ→ℂ,∃f:ℕ→Tan d W,
        Tendsto f atTop (𝓝 p)∧
        (∀j,IsQCAnalytic (R j) (βR j))∧(∀j,R j 0=0)∧
        (∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (a (φ (ψ j)))→DifferentiableAt ℂ (R j) z)∧
        (∀j,DifferentiableOn ℂ (conjugateIter d (a (φ (ψ j))) (R j))
          (R j '' {z|greenPotential d (a (φ (ψ j))) z<h}))∧
        (∀j,Nrm d (conjugateIter d (a (φ (ψ j))) (R j)))∧
        (∀j z,s<greenPotential d (a (φ (ψ j))) z→Iinv j (R j z)=Hq (Cinv (φ (ψ j)) z))∧
        (∀j,DifferentiableOn ℂ (Iinv j) (R j '' {z|s<greenPotential d (a (φ (ψ j))) z}))∧
        (∀j,EqOn (fn (f j)) (conjugateIter d (a (φ (ψ j))) (R j)) (closure W))∧
        (∃mark:ℂ,mark≠0∧∀ᶠ j in atTop,‖J (φ (ψ j)) mark/R j mark-1‖<ε))→
      Tendsto g atTop (𝓝 p):=by
  intro hMates
  by_contra hn
  rw[Metric.tendsto_nhds] at hn
  push_neg at hn
  obtain ⟨δ,hδ,hFreq⟩:=hn
  obtain ⟨φ,hφ,hBad⟩:=extraction_of_frequently_atTop hFreq
  obtain ⟨ψ,hψ,R,βR,Iinv,f,hf,hR,hR0,hRy,hRHol,hRNorm,
    hInv,hInvHol,hfEq,mark,hmark,hNear⟩:=hMates φ hφ
  have hEq:∀ᶠ j in atTop,R j=J (φ (ψ j)):=by
    filter_upwards[hNear] with j hj
    have hExt:=actual_mating_projector_exterior_only_comparison hd
      (hHeight (φ (ψ j))) (hInv j) (hInvHol j) hLy (hLj (φ (ψ j)))
      hLyHol (hLjHol (φ (ψ j))) (hLjInj (φ (ψ j)))
    exact actual_mating_projector_single_mark_of_isolation hd hε hIso (ha (φ (ψ j))) (hR j) (hJ _) (hR0 j) (hJ0 _)
      (hRy j) (hJy _) hsh (hRHol j) (hJHol _) hExt (hRNorm j) (hJNorm _) hmark hj
  have hTan:∀ᶠ j in atTop,g (φ (ψ j))=f j:=by
    filter_upwards[hEq] with j hj
    apply Subtype.ext
    ext z
    have he:fn (g (φ (ψ j))) z=fn (f j) z:=by
      rw[hg _ z.2,hfEq _ z.2,hj]
    rw[fn_of _ z.2,fn_of _ z.2] at he
    exact add_right_cancel he
  have hLimit:Tendsto (fun j=>g (φ (ψ j))) atTop (𝓝 p):=hf.congr' (hTan.mono fun _ h=>h.symm)
  obtain ⟨j,hj⟩:=((Metric.tendsto_nhds.1 hLimit δ hδ)).exists
  exact not_lt_of_ge (hBad (ψ j)) hj

end GeneralMultibrot.ActualPrimitiveMovingLabelPointwiseComparison
