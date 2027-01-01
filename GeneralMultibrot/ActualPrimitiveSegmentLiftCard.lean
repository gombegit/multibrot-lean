/- Actual source Seg quotient's lift count over a genuine projected
orientation. Every source class lifts one common canonical path
after the actual physical trim-homeomorphism, and distinct classes
remain distinct as true proper homotopies. Exact local component
degree follows from the already verified polynomial lifting theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveSegmentClassChain
public import GeneralMultibrot.ActualPrimitiveThinLiftCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveProperClassEquiv GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
open GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses GeneralMultibrot.ActualPrimitiveThinLiftCount
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.ActualPrimitiveProperLiftClasses GeneralMultibrot.ActualPrimitiveProjectedNontrivial
namespace GeneralMultibrot.ActualPrimitiveSegmentLiftCard
set_option maxHeartbeats 4000000

variable {d p n:ℕ}[NeZero p]{c:ℂ}{M M':Marked d p c}
local notation "F"=> (criticalIter d c)^[n]

/-- Actual lift count of the true oriented quotient, for one
actual source disk and one actual selected outgoing arc. The
geometric low-tail premises are the physical marking properties,
not assumptions on class number. -/
theorem actual_segment_lift_card {D ι A:Type}
    (hd:2≤d)(hSub:∀i,closure (M.B i)⊆M'.B i)
    (V:Set ℂ)(hV:V⊆(PolynomialCovering.criticalValueSet d c n)ᶜ)
    {N:Option D→Filter ℂ}{P:Option D→ℂ→ℂ}{h:Option D→ℝ}
    (H:Sys (physicalSource (d:=d) (c:=c) (n:=n) V) N P h)(L:LowSystem H)
    {Y:Set ℂ}{N':ι→Filter ℂ}{Q:ι→ℂ→ℂ}{k:ι→ℝ}
    (G:Sys Y N' Q k)(R:LowSystem G)(hYo:IsOpen Y)
    (hCompact:∀C:Set Y,IsCompact C→∀e,(Subtype.val '' C)ᶜ∈N' e)
    (E:V≃ₜY)
    (b:A→Arc Q k)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))
    (j:D)(i:ZMod p)(x:ℂ)(hx:x∈M.pre n i)
    (hN:N (some j)=𝓝ˢ (closure (connectedComponentIn (M.pre n i) x)))
    {y:ℂ}(hy:y∈M.B i)(hReg:y∉PolynomialCovering.criticalValueSet d c n)
    {ι':Type}(O:ι'→Set V)(hO:∀j,IsOpen (O j))(hSep:Pairwise (Disjoint on O))
    (K:Set V)(hK:IsCompact K)(hCover:Kᶜ⊆⋃j,O j)(e:ι')
    (hE:∀z∈O e,(z:ℂ)∈M'.B i)
    (α:A)
    (hStart:∀s:GenuineSegment H L,s.src=j→∃r>0,∀t:J,(t:ℝ)<r→
      physicalProjection (d:=d) (c:=c) (n:=n) V (s.path t)∈O e)
    (hCanon:∀B:MarkedPath (Y:=Y) (b α),∃r>0,∀t:J,(t:ℝ)<r→E.symm (B.path t)∈O e):
    let q:=E∘physicalProjection (d:=d) (c:=c) (n:=n) V
    let hq:=E.isProperMap.comp (actual_polynomial_projection_proper (d:=d) (c:=c) (n:=n) hd V)
    {s:Seg H L|src H L s=j∧proj H L G R q hq b hneq hYo s=some α}.encard≤
      (M.actualTower hd).deg d n ⟨connectedComponentIn (M.pre n i) x,⟨i,x,hx,rfl⟩⟩:=by
  classical
  intro q hq
  let S₀: Set (Seg H L):={s|src H L s=j∧proj H L G R q hq b hneq hYo s=some α}
  change S₀.encard≤_
  rcases S₀.eq_empty_or_nonempty with hEmpty|hNon
  · rw [hEmpty,encard_empty];exact bot_le
  obtain ⟨s₀,hs₀⟩:=hNon
  let s:↥S₀→GenuineSegment H L:=fun z=>Quotient.out z.val
  have hS(z:S₀):mk H L (s z)=z.val:=Quotient.out_eq _
  have hSrc(z:S₀):(s z).src=j:=by have hh:=z.property.1;rw [←hS z,mk_src] at hh;exact hh
  have hSel(z:S₀):rawProj H L q b (s z)=some α:=by
    have hh:=z.property.2
    rw [←hS z] at hh
    exact hh
  have hM(z:S₀):∃B:MarkedPath (Y:=Y) (b α),PHom (q∘(s z).path) B.path:=
    (rawProj_some_iff H L G R q b hneq hYo (s z) α).1 (hSel z)
  choose B hB using hM
  let u₀:S₀:=⟨s₀,hs₀⟩
  let γ:J→V:=E.symm∘(B u₀).path
  have hγ:Continuous γ:=E.symm.continuous.comp (path_cont G (B u₀))
  have hProj(z:S₀):PHom (physicalProjection (d:=d) (c:=c) (n:=n) V∘(s z).path) γ:=by
    have he:=phom_trans (hB z) (actual_same_arc_phom G (B z) (B u₀) hCompact)
    have hh:PHom (E.symm∘(q∘(s z).path)) (E.symm∘(B u₀).path):=(phom_homeomorph_iff E.symm).2 he
    simpa only [q,Function.comp_def,Homeomorph.symm_apply_apply,γ] using hh
  have hPhys(z:S₀)(U:Set ℂ)(hU:IsOpen U)(hCl:closure (connectedComponentIn (M.pre n i) x)⊆U):
      ∃r>0,∀t:J,(t:ℝ)<r→((s z).path t:ℂ)∈U:=by
    have hUN:U∈N (some j):=by rw [hN];exact hU.mem_nhdsSet.2 hCl
    obtain ⟨ε,hε,hLow⟩:=(H.af (some j)).low U hUN
    obtain ⟨r,hr,hR⟩:=(s z).start (min ε (h (some j))) (lt_min hε (H.pos _))
    refine ⟨r,hr,fun t ht=>?_⟩
    obtain ⟨w,hw,hW⟩:=hR t ht
    have hwS:w∈S (h (some j)):=S_mono (min_le_right _ _) hw
    have hwε:w.im<ε:=hw.2.trans_le (min_le_left _ _)
    rw [hSrc z] at hW
    exact hW ▸ hLow w hwS hwε
  have hDistinct:Pairwise fun z w:S₀=>¬∃γ:J→physicalSource (d:=d) (c:=c) (n:=n) V,
      PHom (s z).path γ∧PHom (s w).path γ:=by
    intro z w hne
    exact segment_distinct_no_common H L (s z) (s w) (fun he=>hne (Subtype.ext ((hS z).symm.trans (he.trans (hS w)))))
  obtain ⟨hFinite,hCard⟩:=actual_thin_class_count (M':=M') hd hSub V hV i x hx hy hReg O hO hSep K hK hCover e hE
    γ hγ (fun z:S₀=>(s z).path) (fun z=>(s z).proper.continuous) hProj hPhys (fun z=>hStart (s z) (hSrc z)) (hCanon (B u₀)) hDistinct
  letI:Finite S₀:=hFinite
  have hSf:S₀.Finite:=Set.toFinite S₀
  rw [hSf.encard_eq_coe_toFinset_card,←Set.ncard_eq_toFinset_card S₀ hSf,←Nat.card_coe_set_eq]
  exact_mod_cast hCard

end GeneralMultibrot.ActualPrimitiveSegmentLiftCard
