/- Analytic restriction is injective on every genuine connected
positive Green cap. Consequently any finite adjacent ladder propagates
small canonical scalar fixedness UP to a larger comparison cap,
without asserting its rank. -/
module
public import GeneralMultibrot.ActualPrimitiveSharedInputAdjacentProjection
public import GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveTanGermIdentity
namespace GeneralMultibrot.ActualPrimitiveProjectionLadderFixedness
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_cap_restriction_injective {d:ℕ}(hd:2≤d)
    {y:ℂ}(hy:y∈multibrotSet d){H:ℂ≃ₜℂ}(hH0:H 0=0)
    {s t:ℝ}(hs:0<s)(hst:s≤t):
    Function.Injective (tanRestrict (d:=d)
      (show cap d y H s⊆cap d y H t from fun z hz=>hz.trans_le hst)):=by
  let hSub:cap d y H s⊆cap d y H t:=fun z hz=>hz.trans_le hst
  obtain ⟨hsO,hsD,hsB,hsK,hsCl,hs0⟩:=actual_mated_open_cap hd hy H hs
  obtain ⟨htO,htD,htB,htK,htCl,ht0⟩:=actual_mated_open_cap hd hy H (hs.trans_le hst)
  have h0s:(0:ℂ)∈cap d y H s:=hH0 ▸ hs0
  have h0t:(0:ℂ)∈cap d y H t:=hH0 ▸ ht0
  intro A B hEq
  apply actual_tan_eq_of_germ htO htD.isPathConnected.isConnected.isPreconnected h0t
  filter_upwards[hsO.mem_nhds h0s] with z hz
  have h:fn (tanRestrict hSub A) z=fn (tanRestrict hSub B) z:=by rw[hEq]
  rwa[fn_tanRestrict_eq hSub A (subset_closure hz),
    fn_tanRestrict_eq hSub B (subset_closure hz)] at h

theorem actual_adjacent_fixedness_of_projection_germ
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}(hH0:H 0=0)
    {X V:Set ℂ}(hV:V⊆X){q₀:Tan d X}
    {a' a h₁ b₁ c₁ e₁ h₂ b₂ c₂ e₂:ℝ}{χ₁ χ₂:ℂ→ℝ}
    (he₂:0<e₂)(he:e₂≤e₁)
    (A:Projection d y H X q₀ a' a h₁ b₁ c₁ e₁ χ₁)
    (B:Projection d y H V (tanRestrict hV q₀) a' a h₂ b₂ c₂ e₂ χ₂)
    (hG:∀ᶠ q in 𝓝 q₀,B.proj (tanRestrict hV q)=
      tanRestrict (show cap d y H e₂⊆cap d y H e₁ from fun z hz=>hz.trans_le he) (A.proj q)):
    ∀ᶠ q in 𝓝 q₀,(B.proj (tanRestrict hV q)=tanRestrict B.sub (tanRestrict hV q)↔
      A.proj q=tanRestrict A.sub q):=by
  let hSub:cap d y H e₂⊆cap d y H e₁:=fun z hz=>hz.trans_le he
  have hInj:=actual_cap_restriction_injective hd hy hH0 he₂ he
  filter_upwards[hG] with q hq
  have hQ:tanRestrict B.sub (tanRestrict hV q)=tanRestrict hSub (tanRestrict A.sub q):=by
    apply Subtype.ext
    ext z
    rfl
  rw[hq,hQ]
  exact hInj.eq_iff

/-- Finitely many adjacent equivalences compose in the SAME germ.
The actual geometrical bands, scalars and physical maps are fixed
before invoking this elementary chain. -/
theorem actual_finite_ladder_fixedness
    {E:Type*}[TopologicalSpace E]{q₀:E}
    {n:ℕ}{P:ℕ→E→Prop}
    (hAdj:∀i<n,∀ᶠ q in 𝓝 q₀,P (i+1) q↔P i q):
    ∀ᶠ q in 𝓝 q₀,P n q↔P 0 q:=by
  induction n with
  | zero=>exact Eventually.of_forall (fun _=>Iff.rfl)
  | succ n ih=>
    have hprev:=ih (fun i hi=>hAdj i (Nat.lt_succ_of_lt hi))
    filter_upwards[hprev,hAdj n (Nat.lt_succ_self n)] with q h1 h2 using h2.trans h1
end GeneralMultibrot.ActualPrimitiveProjectionLadderFixedness
