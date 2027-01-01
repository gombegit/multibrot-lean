/- The physical root crossing, connector and Green profiles are all
proved uniformly. This theorem plugs in the genuine sibling terminal
ray estimate from Section 21, without introducing new model inputs. -/
module
public import GeneralMultibrot.ActualRootCrossingRectangle
public import GeneralMultibrot.UnboundedHardCopyAssembly
public import GeneralMultibrot.SatelliteActualTerminalChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedNearRoot (Cyc)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Entry)
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.ParamRays (Full Par Wk Lem2)
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualPhysicalCrossingProfiles
open GeneralMultibrot.UnboundedHardCopyAssembly GeneralMultibrot.UnboundedHardBarrierProfiles
open GeneralMultibrot.UnboundedHardBarrierCore (coord)
namespace GeneralMultibrot.ActualHardProfilesFromTerminal
variable [Deg:CuspDegree]
set_option maxHeartbeats 1400000
set_option linter.concreteInstances false

theorem actual_hard_rayProfiles {C Λ:ℝ}(hC:0<C)
    {𝓒:Set (Cyc.Sat C Λ)}(hE:Entry 𝓒)
    {C₂ C₀ A:ℝ}(hC₂:1≤C₂)(hC₀:0<C₀)(hA:0<A)
    (hSmall:2*Real.pi/A≤min (Real.exp Λ/4) (1/2)) :
    ∃ k₀ J₀:ℕ,∃ B K₀ K:ℝ,1≤B∧1≤K₀∧1≤K ∧
      ∀ X:Full C Λ,X.sat∈𝓒→k₀≤X.k→
      ∀ E:ExteriorData Deg.d,(∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)→
      ∀ Φ:ℂ→ℂ,∀ θ₀ θ₁:ℝ,∀ a:ℂ,Par X Φ θ₀ θ₁→Wk X Φ θ₀ θ₁ a→
      ∀ size:ℝ,Lem2 X size C₂ C₀ A→∀ H:ℝ,
      ∀ q:ℕ,K*X.U≤q→∀ γ:ℝ,θ₀<γ→γ-θ₀<(Deg.d:ℝ)^(-(X.n*(q-1):ℝ))→
      (∀ s:ℝ,(q:ℝ)-4≤s→∃ T:ℂ,A<‖T‖∧coord X.Y.ψ T=depthPoint X.n E γ s∧
        ‖T-(q:ℂ)‖<(q:ℝ)^(1/4:ℝ)) →
      (100:ℝ)≤q ∧ J₀≤q/2 ∧ A≤(q:ℝ)/2 ∧
      0≤K₀*X.U ∧ K₀*X.U≤(q:ℝ)/100 ∧ Real.logb (Deg.d:ℝ) B≤(q:ℝ)/100 ∧
      RayProfiles X.n q J₀ E X.Y.ψ A (K₀*X.U) H B θ₀ θ₁ γ := by
  obtain ⟨kR,K₀,hK₀,HR⟩:=actual_physical_crossing_fields hC schottky hE hC₂ hC₀ hA
  obtain ⟨kG,J₀,B,hB,HG⟩:=actual_physical_green_profile (C:=C) (Λ:=Λ) hC schottky
  let K := max (100*K₀) (max (2*A) (max (2*(J₀:ℝ)) (100*max 0 (Real.logb (Deg.d:ℝ) B))))
  have hK1:1≤K:=by dsimp [K];exact (show 1≤100*K₀ by linarith).trans (le_max_left _ _)
  refine ⟨max kR kG,J₀,B,K₀,K,hB,hK₀,hK1,?_⟩
  intro X hX hk E hEE Φ θ₀ θ₁ a P W size L H q hq γ hγ hgap hSibling
  have hU:1≤X.U:=X.one_le
  have hU0:0≤X.U:=zero_le_one.trans hU
  have hKq:K≤(q:ℝ):=(le_mul_of_one_le_right (by linarith) hU).trans hq
  have hK₀q:100*K₀*X.U≤(q:ℝ):=(mul_le_mul_of_nonneg_right (le_max_left _ _) hU0).trans hq
  have hq100:100≤(q:ℝ):=by nlinarith
  have hAq:A≤(q:ℝ)/2:=by
    have h:=(le_max_left (2*A) _).trans ((le_max_right (100*K₀) _).trans hKq)
    linarith
  have hJq:(J₀:ℝ)≤(q:ℝ)/2:=by
    have h:=(le_max_left (2*(J₀:ℝ)) _).trans ((le_max_right (2*A) _).trans ((le_max_right (100*K₀) _).trans hKq))
    linarith
  have hJqNat:2*J₀≤q:=by exact_mod_cast (show 2*(J₀:ℝ)≤(q:ℝ) by linarith)
  have hBq:Real.logb (Deg.d:ℝ) B≤(q:ℝ)/100:=by
    have h:=(le_max_right (2*(J₀:ℝ)) _).trans ((le_max_right (2*A) _).trans ((le_max_right (100*K₀) _).trans hKq))
    have h':=le_max_right (0:ℝ) (Real.logb (Deg.d:ℝ) B)
    linarith
  have hKq1:K₀*X.U≤(q:ℝ):=by linarith
  have hU1:0≤K₀*X.U:=by positivity
  have hUq:K₀*X.U≤(q:ℝ)/100:=by linarith
  obtain ⟨hInj,hNoRoot⟩:=coord_injective_full_far (Real.exp_pos Λ) hA hSmall P.inj
  obtain ⟨hR₀,hR₁,hCon⟩:=HR K₀ le_rfl X hX ((le_max_left _ _).trans hk) E hEE Φ θ₀ θ₁ a P W
  refine ⟨hq100,by omega,hAq,hU1,hUq,hBq,?_⟩
  constructor
  case green=> exact HG X.Y ((le_max_right _ _).trans hk)
  case root₀=>
    intro s hs
    obtain ⟨z,hz,he,hb⟩:=hR₀ s (by linarith)
    exact ⟨z,hz.le,he,hb⟩
  case root₁=>
    intro s hs
    obtain ⟨z,hz,he,hb⟩:=hR₁ s (by linarith)
    exact ⟨z,hz.le,he,hb⟩
  case sibling=>
    intro s hs
    obtain ⟨T,hT,he,hb⟩:=hSibling s hs
    have hq1:1≤(q:ℝ):=by linarith
    have he₁:(q:ℝ)^(1/4:ℝ)≤(q:ℝ)^(1/2:ℝ):=
      Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    have he₂:(q:ℝ)^(1/2:ℝ)≤(q:ℝ)/4:=by
      rw [←Real.sqrt_eq_rpow,Real.sqrt_le_iff]
      exact ⟨by positivity,by nlinarith⟩
    exact ⟨T,hT.le,he,hb.le.trans (he₁.trans he₂)⟩
  case connector=>
    intro z₀ hz₀ he₀ θ hθ
    obtain ⟨T₀,hT₀,hEq,hb,HCon⟩:=hCon size L q hKq1 γ hγ hgap
    have hEq₀:T₀=z₀:=hInj hT₀.le hz₀ (hEq.trans he₀.symm)
    obtain ⟨T,hT,hEqT,hbT⟩:=HCon θ hθ
    have hPow:(Deg.d:ℝ)^(-(3*X.n:ℝ))≤1:=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega))
        (by have hn:=X.Y.n_pos;push_cast;linarith)
    have hUb:K₀≤K₀*X.U:=le_mul_of_one_le_right (by linarith) hU
    refine ⟨T,hT.le,hEqT,?_⟩
    rw [←hEq₀]
    refine hbT.trans ((mul_le_of_le_one_right (by linarith) hPow).trans (hUb.trans ?_))
    linarith
end GeneralMultibrot.ActualHardProfilesFromTerminal
