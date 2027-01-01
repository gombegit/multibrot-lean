/- Actual native radial lift: the chart calibration derives hChart
from its own exterior pair, and the ordinary B10 projection
derives the same equality at any literal integer shift. -/
module
public import GeneralMultibrot.ActualB13CalibratedOrdinaryRoundChart
public import GeneralMultibrot.ActualB13NativeOrdinaryExactChartRadial
public import GeneralMultibrot.ActualB10PhysicalSidePaths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 3000000

theorem actual_calibrated_native_metric_radial
    {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    {Φ L:ℂ→ℂ}{η h₀ h₁ r₀:ℝ}(h0:0<h₀)(h01:h₀≤h₁)(h1:h₁<η)
    (hr₀:r₀≤Real.exp (2*Real.pi*h₀))
    (χ:ℂ≃ₜℂ)
    (hχ:∀z∉K,r₀≤‖θ z‖→χ z=θ z/(Real.exp (2*Real.pi*h₁):ℂ))
    (hLc:ContinuousOn L (S η))(hLm:MapsTo L (S η) 𝔻)
    (hL:∀z∈S η,Φ (L z)=ordinaryPx φ z)
    (k:ℤ):
    let Λ:=Real.exp (2*Real.pi*(h₁-h₀))
    ∃rad:ℝ→ℂ,FullPath 𝔻 (L ((k:ℂ)+(h₁:ℂ)*I)) (L ((k:ℂ)+(h₀:ℂ)*I)) rad∧
      EqOn (Φ∘rad) (physicalChartRadial χ Λ) I₁:=by
  apply actual_native_ordinary_exact_chart_radial h0 h01 h1 hLc hLm χ k
  intro u hu
  have hU:0<u:=h0.trans_le hu.1
  have hz:((k:ℂ)+(u:ℂ)*I)∈S η:=by
    change 0<((k:ℂ)+(u:ℂ)*I).im∧((k:ℂ)+(u:ℂ)*I).im<η
    simpa using And.intro hU (hu.2.trans_lt h1)
  have he:ordinaryPx φ ((k:ℂ)+(u:ℂ)*I)=φ (Real.exp (2*Real.pi*u):ℂ):=by
    rw[add_comm,ordinaryPx_add_int,ordinaryPx]
    congr 1
    rw[show -2*(Real.pi:ℂ)*I*((u:ℂ)*I)=(2*Real.pi*u:ℝ) by push_cast;linear_combination -2*(Real.pi:ℂ)*(u:ℂ)*Complex.I_mul_I,
      ←Complex.ofReal_exp]
  have hW:(Real.exp (2*Real.pi*u):ℂ)∈exterior:=by
    change 1<‖(Real.exp (2*Real.pi*u):ℂ)‖
    rw[norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.one_lt_exp_iff.2 (by positivity)
  have hNorm:r₀≤‖θ (φ (Real.exp (2*Real.pi*u):ℂ))‖:=by
    rw[E.left _ hW,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hr₀.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 (by positivity)))
  rw[hL _ hz,he,hχ _ (E.phi_maps hW) hNorm,E.left _ hW,←Complex.ofReal_div]
  congr 1
  rw[←Real.exp_sub]
  congr 1
  ring

end GeneralMultibrot.ActualNormalizedFilledEnd
