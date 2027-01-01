/- Same literal prepared source and target, genuine thin proper
covering and deck restrictions. Source-only integration. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
public import GeneralMultibrot.ActualPrimitivePseudoThinRestriction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
set_option maxHeartbeats 3400000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]

def sourceExterior:Set ℂ:=physicalDomain (F₀ ⁻¹' U) (fun i:Fin Q.q₀=>closure (Q.e i).val)

theorem actual_source_exterior_regular (z:ℂ)(hz:z∈sourceExterior Q):z∈E₀:=by
  have hT:F₀ z∈trimmed H Q.L Q.r:=by change z∈sourceExterior Q at hz;unfold sourceExterior at hz;rw[Q.he] at hz;exact hz
  exact ⟨hT.1.1,fun hC=>hT.1.2 (actual_values_in_cores Q hC)⟩

def Vreg:Set X₀:=Subtype.val ⁻¹' trimmed H Q.L Q.r
def Ereg:Set E₀:=π₀ ⁻¹' Vreg Q

theorem actual_trim_subset_regular:trimmed H Q.L Q.r⊆X₀:=by
  intro z hz
  exact ⟨hz.1.1,fun hC=>hz.1.2 (ActualPrimitivePseudoPreparedIslandClamp.actual_values_in_cores Q hC)⟩

/-- Actual regular-subtype target and literal trimmed physical plane
are exactly homeomorphic by the physical coordinate. -/
def targetHomeo : Vreg Q ≃ₜ trimmed H Q.L Q.r where
  toFun x:=⟨x.val.val,x.property⟩
  invFun x:=⟨⟨x.val,actual_trim_subset_regular Q x.property⟩,x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _

theorem source_membership (x:E₀):x∈Ereg Q↔(x:ℂ)∈sourceExterior Q:=by
  change (criticalIter d c∘φ)^[τ*p] (x:ℂ)∈trimmed H Q.L Q.r↔_
  change (criticalIter d c∘φ)^[τ*p] (x:ℂ)∈trimmed H Q.L Q.r↔(x:ℂ)∈physicalDomain
    (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (fun j:Fin Q.q₀=>closure (Q.e j).val)
  rw [Q.he]
  rfl

/-- Actual factor-source physical exterior and the restricted regular
subtype are identified by their identical physical complex coordinate. -/
def sourceHomeo : Ereg Q ≃ₜ sourceExterior Q where
  toFun x:=⟨x.val.val,(source_membership Q x.val).1 x.property⟩
  invFun x:=⟨⟨x.val,actual_source_exterior_regular Q x.val x.property⟩,(source_membership Q _).2 x.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.subtype_mk _).subtype_mk _

variable {S:Type*}[TopologicalSpace S]

def upperThin (G:S→X₀):Set S:=G ⁻¹' Vreg Q
def projectionThin (G:S→X₀):upperThin Q G→trimmed H Q.L Q.r:=
  targetHomeo Q ∘ (Vreg Q).restrictPreimage G

theorem actual_thin_projection_cover (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G):
    IsCoveringMap (projectionThin Q G)∧IsProperMap (projectionThin Q G):=
  ⟨(((isCoveringMap_iff_isCoveringMapOn_univ.1 hG).mono (subset_univ (Vreg Q))).isCoveringMap_restrictPreimage).homeomorph_comp (targetHomeo Q),
    (targetHomeo Q).isProperMap.comp (hGp.restrictPreimage (Vreg Q))⟩

theorem actual_upper_factor_domain (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z):
    upperThin Q G=F ⁻¹' Ereg Q:=by
  ext z
  change G z∈Vreg Q↔π₀ (F z)∈Vreg Q
  rw [hComp]


def upperFactorHomeo (G:S→X₀) (F:S→E₀) (hComp:∀z,π₀ (F z)=G z) : upperThin Q G ≃ₜ (F ⁻¹' Ereg Q):=
  Homeomorph.setCongr (actual_upper_factor_domain Q G F hComp)

def factorThin (G:S→X₀) (F:S→E₀) (hComp:∀z,π₀ (F z)=G z) : upperThin Q G→sourceExterior Q:=
  sourceHomeo Q ∘ (Ereg Q).restrictPreimage F ∘ upperFactorHomeo Q G F hComp

theorem actual_thin_factor_cover (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)(hF:IsCoveringMap F)(hFp:IsProperMap F):
    IsCoveringMap (factorThin Q G F hComp)∧IsProperMap (factorThin Q G F hComp):=
  ⟨((((isCoveringMap_iff_isCoveringMapOn_univ.1 hF).mono (subset_univ (Ereg Q))).isCoveringMap_restrictPreimage).comp_homeomorph (upperFactorHomeo Q G F hComp)).homeomorph_comp (sourceHomeo Q),
    (sourceHomeo Q).isProperMap.comp ((hFp.restrictPreimage (Ereg Q)).comp (upperFactorHomeo Q G F hComp).isProperMap)⟩

/-- Literal complex factor equality on the restricted surface. -/
theorem actual_thin_factor_coordinate (G:S→X₀)(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (z:upperThin Q G):(factorThin Q G F hComp z).val=(F z.val).val:=rfl

theorem actual_thin_projection_coordinate (G:S→X₀) (z:upperThin Q G):
    (projectionThin Q G z).val=(G z.val).val:=rfl

/-- A genuine deck transformation of the full actual Galois
projection restricts to an actual thin-surface homeomorphism because
the physical target coordinate is literally preserved. -/
def restrictDeck (G:S→X₀) (T:S≃ₜS)(hT:∀z,G (T z)=G z):upperThin Q G≃ₜupperThin Q G :=by
  have hf:MapsTo T (upperThin Q G) (upperThin Q G):=by
    intro z hz
    change G (T z)∈Vreg Q
    rwa [hT]
  have hInv:MapsTo T.symm (upperThin Q G) (upperThin Q G):=by
    intro z hz
    change G (T.symm z)∈Vreg Q
    rw [←hT (T.symm z),T.apply_symm_apply]
    exact hz
  exact {
    toFun:=hf.restrict
    invFun:=hInv.restrict
    left_inv:=fun z=>Subtype.ext (T.symm_apply_apply z.val)
    right_inv:=fun z=>Subtype.ext (T.apply_symm_apply z.val)
    continuous_toFun:=(T.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun:=(T.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

theorem actual_deck_thin_projection (G:S→X₀) (T:S≃ₜS)(hT:∀z,G (T z)=G z)(z:upperThin Q G):
    projectionThin Q G (restrictDeck Q G T hT z)=projectionThin Q G z:=
  Subtype.ext (congrArg (fun x:X₀=>x.val) (hT z.val))
end GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
