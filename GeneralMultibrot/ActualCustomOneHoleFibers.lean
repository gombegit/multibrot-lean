/-
Private all-degree Multibrot AL1.1. The custom physical-collar end of
an already-filled disk punctured at one smaller full compact continuum
has complete integer deck fibers. Compare the actual ordinary one-hole
cover in both directions; positive deck indices multiply to one on the
ordinary strip, whose genuine complete fibers are already proved.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
public import GeneralMultibrot.CanonicalSingleHoleFibers
public import GeneralMultibrot.TauCeti.Topology.Covering.Homeomorph

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualCustomOneHoleFibers
set_option maxHeartbeats 1500000

/-- Comparison of two actual marked ends above the SAME one-hole
physical domain transfers completeness of the deck group. Both lifts
cover the actual identity on the physical domain. -/
theorem actual_custom_complete_fibers_of_ordinary {Y:Set ℂ}{N:Filter ℂ}
    {P P' θ θ':ℂ→ℂ}{h k:ℝ}(hY:IsOpen Y)
    (A:UniversalEnd Y N θ P h)(B:UniversalEnd Y N θ' P' k)
    (hFib:∀z∈S k,∀w∈S k,P' z=P' w→∃n:ℤ,w=z+n):
    ∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n:=by
  let hm:MapsTo (id:ℂ→ℂ) Y Y:=fun _ hz=>hz
  have hCov:IsCoveringMap hm.restrict:=(Homeomorph.refl Y).isCoveringMap
  have hId:∀z∈Y,deriv (id:ℂ→ℂ) z≠0:=by simp
  obtain ⟨T,R,e,he,Td,Rd,Tm,Rm,hT,hR,hRT,hTR,hTp,_⟩:=actual_cover_low_peripheral_equiv A.af B hY
    differentiableOn_id hId hm hCov (fun O hO=>A.af.low O hO)
  obtain ⟨U,V,j,hj,Ud,Vd,Um,Vm,hU,hV,hVU,hUV,hUp,_⟩:=actual_cover_low_peripheral_equiv B.af A hY
    differentiableOn_id hId hm hCov (fun O hO=>B.af.low O hO)
  let a:ℂ:=(k/2:ℝ)*I
  have ha:a∈S k:=by simp [a,S,B.af.h_pos]
  have hComp:∀z∈S k,P' (T (U z))=P' z:=fun z hz=>(hT _ (Um hz)).trans (hU z hz)
  obtain ⟨l,hl⟩:=hFib a ha (T (U a)) (Tm (Um ha)) (hComp a ha).symm
  have hEq:∀z∈S k,T (U z)=z+l:=B.af.uniq (convex_S k).isPreconnected
    (Td.continuousOn.comp Ud.continuousOn Um) (continuous_id.continuousOn.add continuousOn_const)
    (Tm.comp Um) (fun z hz=>by rw [hComp z hz,B.af.per hz l]) ha hl
  have ha':a+1∈S k:=by simpa using CanonicalIdeal.add_mem ha 1
  have hS:=hEq (a+1) ha'
  rw [hUp a ha,actual_peripheral_lift_int_shift hTp _ (Um ha) j,hEq a ha] at hS
  have hh:=congrArg Complex.re hS
  simp [Complex.mul_re] at hh
  have hEj:(e:ℝ)*(j:ℝ)=1:=by nlinarith
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hjR:1≤(j:ℝ):=by exact_mod_cast (show (1:ℤ)≤j by omega)
  have hOne:e=1:=by
    have hLE:(e:ℝ)≤1:=by
      have hprod:=mul_le_mul_of_nonneg_left hjR heR.le
      simpa [hEj] using hprod
    have hle:e≤1:=by exact_mod_cast hLE
    omega
  intro z hz w hw hPw
  have hTfiber:P' (T z)=P' (T w):=by rw [hT z hz,hT w hw,hPw]
  obtain ⟨n,hn⟩:=hFib _ (Tm hz) _ (Tm hw) hTfiber
  have hzn:z+n∈S h:=CanonicalIdeal.add_mem hz n
  have ht:T (z+n)=T z+n:=by rw [actual_peripheral_lift_int_shift hTp z hz n,hOne,Int.cast_one,mul_one]
  have heq:T w=T (z+n):=hn.trans ht.symm
  have hp:=congrArg R heq
  rw [hRT w hw,hRT _ hzn] at hp
  exact ⟨n,hp⟩

/-- Actual ordinary one-hole chart from a genuine simply connected
filled domain and an actual full compact smaller continuum. -/
theorem actual_custom_one_hole_fibers {D C:Set ℂ}{P θ:ℂ→ℂ}{h:ℝ}
    (hD:IsOpen D)(hDs:IsSimplyConnected D)(hDb:IsBounded D)
    (hC:IsCompact C)(hCc:IsPreconnected C)(hCf:IsPreconnected Cᶜ)(hCn:C.Nontrivial)(hCD:C⊆D)
    (A:UniversalEnd (D\C) (𝓝ˢ C) θ P h):
    ∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n:=by
  let Y:=D\C
  have hY:IsOpen Y:=hD.sdiff hC.isClosed
  have hYb:IsBounded Y:=hDb.subset sdiff_subset
  obtain ⟨φ,θ',E⟩:=exterior_pair_exists hC hCc hCf hCn
  have hYc:=E.conn_sdiff hC.isClosed hD hDs.isPathConnected.isConnected.isPreconnected hCD
  obtain ⟨ρ,B₀⟩:=physical_inner_collar E (Y:=Y) (fun _ hz=>hz.2) hYb ⟨D,hD,hCD,subset_rfl⟩
  obtain ⟨p,C₀,_,ps⟩:=bounded_cover hY hYb hYc (B₀.maps (vertical_middle B₀.rho_pos))
  obtain ⟨P',k,B⟩:=exists_universal_end hY C₀ ps B₀
  exact actual_custom_complete_fibers_of_ordinary hY A B (single_hole_fibers hD hDs hDb hC hCD hCn.nonempty E B)

end GeneralMultibrot.ActualCustomOneHoleFibers
