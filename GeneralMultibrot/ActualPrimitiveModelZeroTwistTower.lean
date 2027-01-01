/- The entire round zero-twist pullback tower is transported
to the literal filled Julia set of the actual model polynomial.
Every finite map is identity on an open Green cap, has the same
QC bound, and obeys the physical polynomial pullback on the
same outer power cutoff. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveExteriorFilledQCTransport
public import GeneralMultibrot.ActualPrimitiveOuterPreservingZeroTwist
public import GeneralMultibrot.RigidityExteriorNormalization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveExteriorFilledQCTransport
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal
namespace GeneralMultibrot.ActualPrimitiveModelZeroTwistTower
set_option maxHeartbeats 6000000

theorem actual_model_zero_twist_tower {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {G:ℕ→ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}{K r t ρ:ℝ}
    (hG:∀n,IsQCAnalytic (G n) (β n))(hK:∀n,(β n).K≤K)
    (hρ:1<ρ)
    (hInner:∀n w,‖w‖^(d^n)<ρ→G n w=w)
    (hPow:∀n w,‖w‖≤t→(G (n+1) w)^d=G n (w^d))
    (hOut:∀n w,r<‖w‖→G n w=G 0 w):
    ∃B:ℕ→ℂ≃ₜℂ,∃γ:ℕ→BeltramiCoeff,
      (∀n,IsQCAnalytic (B n) (γ n))∧(∀n,(γ n).K≤K)∧
      (∀n,EqOn (B n) id (filledJuliaSet d y))∧
      (∀n,∀z∉filledJuliaSet d y,globalPhi d hd y (B n z)=G n (globalPhi d hd y z))∧
      (∀n,(B n) '' (filledJuliaSet d y)ᶜ=(filledJuliaSet d y)ᶜ)∧
      (∀n,∀z∉filledJuliaSet d y,r<‖globalPhi d hd y z‖→B n z=B 0 z)∧
      (∀n,∀z∉filledJuliaSet d y,‖globalPhi d hd y z‖≤t→
         criticalIter d y (B (n+1) z)=B n (criticalIter d y z))∧
      (∀n z,(Real.exp (greenPotential d y z))^(d^n)<ρ→B n z=z):=by
  let U: Set ℂ:=(filledJuliaSet d y)ᶜ
  let V: Set ℂ:={w:ℂ|1<‖w‖}
  let φ:=globalPhi d hd y
  let χ:=globalChi d hd y
  have hUo:IsOpen U:=(isClosed_filledJuliaSet hd y).isOpen_compl
  have hVo:IsOpen V:=isOpen_lt continuous_const continuous_norm
  have hG0:=greenPotential_zero_of_mem hd hy
  have hdom (z:ℂ)(hz:z∈U):(y,z)∈dynamicalDomain d:=by
    change greenPotential d y 0<greenPotential d y z
    rw[hG0];exact greenPotential_pos_of_not_mem_filled hd hz
  have hround (w:ℂ)(hw:w∈V):(y,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖w‖
    rwa[hG0,Real.exp_zero]
  have hφ:DifferentiableOn ℂ φ U:=by
    change DifferentiableOn ℂ (globalPhi d hd y) (filledJuliaSet d y)ᶜ
    rw[←actual_domain_eq_basin d hd hy]
    exact differentiableOn_globalPhi d hd y
  have hχ:DifferentiableOn ℂ χ V:=globalChi_holomorphic d hd hy
  have hφnorm (z:ℂ)(hz:z∈U):‖φ z‖=Real.exp (greenPotential d y z):=
    (globalChart d hd).phi_norm (y,z) (hdom z hz)
  have hφm:MapsTo φ U V:=fun z hz=>by
    change 1<‖φ z‖
    rw[hφnorm z hz,←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hχm:MapsTo χ V U:=by
    intro w hw
    have h:χ w∈{z:ℂ|greenPotential d y 0<greenPotential d y z}:=
      (globalChart d hd).chi_maps (y,w) (hround w hw)
    rwa[actual_domain_eq_basin d hd hy] at h
  have hL:∀z∈U,χ (φ z)=z:=fun z hz=>(globalChart d hd).chi_phi (y,z) (hdom z hz)
  have hR:∀w∈V,φ (χ w)=w:=fun w hw=>(globalChart d hd).phi_chi (y,w) (hround w hw)
  have hGV (n:ℕ):G n ''V=V:=by
    have hId:EqOn (G n) id (closedBall (0:ℂ) 1):=by
      intro w hw
      exact hInner n w ((pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw)).trans_lt hρ)
    have he:G n ''closedBall (0:ℂ) 1=closedBall (0:ℂ) 1:=by
      rw[image_congr hId,image_id]
    have hV:V=(closedBall (0:ℂ) 1)ᶜ:=by ext z;simp[V,mem_closedBall_zero_iff]
    rw[hV,(G n).image_compl,he]
  let C (n:ℕ):Set ℂ:={z:ℂ|(Real.exp (greenPotential d y z))^(d^n)<ρ}
  have hC (n:ℕ):IsOpen (C n):=isOpen_lt ((Real.continuous_exp.comp ((continuous_greenPotential d hd).comp (show Continuous (fun z:ℂ=>(y,z)) by fun_prop))).pow _) continuous_const
  have hKC (n:ℕ):filledJuliaSet d y⊆C n:=by
    intro z hz
    change (Real.exp (greenPotential d y z))^(d^n)<ρ
    rw[greenPotential_zero_of_mem_filled hd hz,Real.exp_zero,one_pow]
    exact hρ
  have hCInner (n:ℕ):∀z∈C n∩U,G n (φ z)=φ z:=by
    intro z hz
    apply hInner
    rw[hφnorm z hz.2]
    exact hz.1
  have hExist (n:ℕ):∃B:ℂ≃ₜℂ,∃γ:BeltramiCoeff,
      IsQCAnalytic B γ∧γ.K≤(β n).K∧EqOn B id (C n)∧
      (∀z∈U,B z=χ (G n (φ z)))∧B ''U=U∧(∀z∈U,φ (B z)=G n (φ z)):=
    actual_exterior_filled_QC_transport (isClosed_filledJuliaSet hd y) rfl hVo
      hφ hχ hφm hχm hL hR (hG n) (hGV n) (hC n) (hKC n) (hCInner n)
  choose B γ hB hBK hBId hBform hBU hBφ using hExist
  have hBm (n:ℕ):MapsTo (B n) U U:=fun z hz=>hBU n ▸ mem_image_of_mem (B n) hz
  have hF (z:ℂ)(hz:z∈U):criticalIter d y z∈U:=by
    intro he
    exact hz (by rw[←preimage_filledJuliaSet hd y];exact he)
  have hDyn (z:ℂ)(hz:z∈U):φ (criticalIter d y z)=(φ z)^d:=
    (globalChart d hd).conjugacy (y,z) (hdom z hz)
  refine ⟨B,γ,hB,(fun n=>(hBK n).trans (hK n)),
    (fun n=>(hBId n).mono (hKC n)),hBφ,hBU,?_,?_,?_⟩
  · intro n z hz hzt
    rw[hBform n z hz,hBform 0 z hz,hOut n _ hzt]
  · intro n z hz hzt
    apply (show InjOn φ U from fun x hx y hy he=>(hL x hx).symm.trans ((congrArg χ he).trans (hL y hy)))
      (hF _ (hBm _ hz)) (hBm _ (hF _ hz))
    rw[hDyn _ (hBm _ hz),hBφ _ z hz,hBφ _ _ (hF _ hz),hDyn z hz,hPow n _ hzt]
  · exact hBId
end GeneralMultibrot.ActualPrimitiveModelZeroTwistTower
