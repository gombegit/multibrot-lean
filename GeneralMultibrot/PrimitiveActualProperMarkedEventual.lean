/- Test actual proper paths by the eventual compact-middle lift
condition without prespecifying end labels. Compact exhaustion
supplies their true labels; disjointness of actual low collars makes
the tested selected orientation agree with both true labels. -/
module
public import GeneralMultibrot.PrimitiveActualEventualLowLiftChain
public import GeneralMultibrot.ActualPrimitiveThinCoverEndsChain
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped unitInterval Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.PrimitiveActualLowMiddleLift GeneralMultibrot.PrimitiveActualEventualLiftTest
open GeneralMultibrot.ActualPrimitiveProperEndExhaustion
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.PrimitiveActualProperMarkedEventual
set_option maxHeartbeats 2000000
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)(L:LowSystem H)
variable (a:Arc P h)(β:J→physicalDomain U K)(hp:IsProperMap β)
include C H Ex L hp in
theorem actual_proper_marked_iff_eventual :
    (∃B:MarkedPath (Y:=physicalDomain U K) a,B.path=β)↔
      ∃n₀:ℕ,∀n≥n₀,MiddleLow H L a.e a.f β a.T n:=by
  constructor
  · rintro ⟨B,hB⟩
    have hLo:∃r>0,∀t:J,(t:ℝ)<r→B.lift t∈S (L.k a.e):=by
      obtain ⟨r,hr,hR⟩:=B.start (L.k a.e) (L.pos _)
      exact ⟨r,hr,fun t ht=>⟨(B.maps t).1,hR t ht⟩⟩
    have hHi:∃r>0,∀t:J,1-r<(t:ℝ)→a.T (B.lift t)∈S (L.k a.f):=by
      obtain ⟨r,hr,hR⟩:=B.finish (L.k a.f) (L.pos _)
      exact ⟨r,hr,fun t ht=>⟨(a.L.m (B.maps t)).1,hR t ht⟩⟩
    exact actual_full_low_to_eventual H L a.e a.f β a.T B.lift B.maps
      (fun t=>by rw [←hB];exact B.projects t) hLo hHi
  · intro hE
    obtain ⟨e,f,hS,hF⟩:=actual_physical_proper_path_ends C H Ex L β hp
    obtain ⟨r,hr,hR⟩:=hS (L.k e) (L.pos e)
    obtain ⟨s,hs,hT⟩:=hF (L.k f) (L.pos f)
    obtain ⟨k,hk⟩:=hE
    obtain ⟨m,hm⟩:=eventual_cut_low_lt (min r s) (lt_min hr hs)
    let n:=max k m
    have hn:=hm n (le_max_right _ _)
    obtain ⟨g,hg,hg0,hg1⟩:=hk n (le_max_left _ _)
    have hE0:β (cutLow n)∈O H L a.e:=by
      refine ⟨(g 0).val,hg0,?_⟩
      simpa only [between_zero] using hg 0
    have hE1:β (cutHigh n)∈O H L a.f:=by
      refine ⟨a.T (g 1).val,hg1,?_⟩
      rw [a.L.c _ (g 1).property]
      simpa only [between_one] using hg 1
    have hS0:β (cutLow n)∈O H L e:=hR _ (hn.trans_le (min_le_left _ _))
    have hS1:β (cutHigh n)∈O H L f:=hT _ (by
      change 1-s<1-(cutLow n:ℝ)
      linarith [hn.trans_le (min_le_right _ _)])
    have he:e=a.e:=by
      by_contra hne;exact disjoint_left.1 (Odisj H L hne) hS0 hE0
    have hf:f=a.f:=by
      by_contra hne;exact disjoint_left.1 (Odisj H L hne) hS1 hE1
    exact (actual_marked_iff_eventual H L C.openDomain β hp.continuous a (he ▸ hS) (hf ▸ hF)).2 ⟨k,hk⟩
end GeneralMultibrot.PrimitiveActualProperMarkedEventual
