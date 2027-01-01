/- True trimmed target = physical original exterior with the closed
low marked contour disks removed. The explicit radial homeomorphism
transports proper homotopy and triviality in BOTH directions; a
projected segment may be classified using the original complete
canonical family after this true analytic collar change. -/
module
public import GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
public import GeneralMultibrot.ActualPrimitiveCanonicalContours
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualPrimitiveCanonicalContours
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses
set_option maxHeartbeats 3500000

/-- Actual proper homotopy is invariant under a genuine physical
homeomorphism. No common lift, representative regularity or endpoint
assumption beyond the actual proper homotopy. -/
theorem phom_homeomorph_iff {X Z:Type}[TopologicalSpace X][TopologicalSpace Z]
    (E:X≃ₜZ){α β:J→X}:PHom (E∘α) (E∘β)↔PHom α β:=by
  have push {X Z:Type}[TopologicalSpace X][TopologicalSpace Z](E:X≃ₜZ)
      {α β:J→X}:PHom α β→ PHom (E∘α) (E∘β):=by
    rintro ⟨G,hG,h0,h1⟩
    exact ⟨E∘G,E.isProperMap.comp hG,fun t=>congrArg E (h0 t),fun t=>congrArg E (h1 t)⟩
  constructor
  · intro hh
    have h:=push E.symm hh
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using h
  · exact push E

/-- Genuine trivial proper classes are equally invariant. Compact
obstacles are moved by the SAME physical homeomorphism. -/
theorem ptriv_homeomorph_iff {X Z:Type}[TopologicalSpace X][TopologicalSpace Z]
    (E:X≃ₜZ)(α:J→X):PTriv (E∘α)↔PTriv α:=by
  have push {X Z:Type}[TopologicalSpace X][TopologicalSpace Z](E:X≃ₜZ)
      (α:J→X):PTriv α→ PTriv (E∘α):=by
    intro hh K hK
    obtain ⟨β,hβ,hAvoid⟩:=hh (E.symm '' K) (hK.image E.symm.continuous)
    refine ⟨E∘β,(phom_homeomorph_iff E).2 hβ,fun t ht=>?_⟩
    exact hAvoid t ⟨E (β t),ht,E.symm_apply_apply _⟩
  constructor
  · intro hh
    have h:=push E.symm (E∘α) hh
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using h
  · exact push E α

variable {d p:ℕ}[NeZero p]{c:ℂ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (T:Marked d p c)(y:Fin p→ℝ)

def cut : Option (Fin p)→ℝ:=fun e=>e.elim 0 y

/-- Identity of literal physical sets, proved including equality
height. The discarded frontier is the actual periodic contour, not
part of the source regular target. -/
theorem actual_trimmed_target_eq
    (hy:∀i,0<y i∧y i<L.k (some i)/2)
    (hT:∀i:ZMod p,T.K i=K (phase i)∧T.B i=T.K i∪P (some (phase i)) '' S (y (phase i))∧
      frontier (T.B i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+(y (phase i):ℂ)*I)) '' Icc 0 1):
    trimmed H L (cut y)=U\⋃ i:ZMod p,closure (T.B i):=by
  have hyK(i:Fin p):y i<L.k (some i):=(hy i).2.trans (half_lt_self (L.pos _))
  ext z
  constructor
  · intro hz
    refine ⟨hz.1.1,?_⟩
    intro hzB
    obtain ⟨i,hi⟩:=mem_iUnion.1 hzB
    rw [closure_eq_self_union_frontier,(hT i).2.2,(hT i).2.1] at hi
    rcases hi with (hi|⟨w,hw,heq⟩)|⟨t,ht,heq⟩
    · exact hz.1.2 (mem_iUnion.2 ⟨phase i,(hT i).1 ▸ hi⟩)
    · exact not_lt_of_ge hw.2.le (hz.2 (some (phase i)) w (S_mono (hyK _).le hw) heq)
    · let w:ℂ:=(t:ℂ)+(y (phase i):ℂ)*I
      have hw:w∈S (L.k (some (phase i))):=by simp [w,S,(hy _).1,hyK]
      have hBad:=hz.2 (some (phase i)) w hw heq
      simp [cut,w] at hBad
  · intro hz
    have hzY:z∈physicalDomain U K:=by
      refine ⟨hz.1,?_⟩
      intro hKz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hKz
      let i:=ZMod.finEquiv p j
      have hij:phase i=j:=by simp [i,phase]
      exact hz.2 (mem_iUnion.2 ⟨i,subset_closure (T.Ksub i (by rw [(hT i).1,hij];exact hj))⟩)
    refine ⟨hzY,?_⟩
    intro e w hw heq
    cases e with
    | none=>exact hw.1
    | some j=>
      change y j<w.im
      by_contra! hh
      let i:=ZMod.finEquiv p j
      have hij:phase i=j:=by simp [i,phase]
      apply hz.2
      refine mem_iUnion.2 ⟨i,?_⟩
      rcases lt_or_eq_of_le hh with hlt|he
      · apply subset_closure
        rw [(hT i).2.1,hij]
        exact Or.inr ⟨w,⟨hw.1,hlt⟩,heq⟩
      · apply frontier_subset_closure
        rw [(hT i).2.2,hij]
        have hRep:w=(w.re:ℂ)+(y j:ℂ)*I:=by rw [←he];exact (Complex.re_add_im w).symm
        have hW:= (actual_low_circle_real_param H (some j) (hy j).1
          ((hyK j).trans ((L.half (some j)).trans_lt (half_lt_self (H.pos (some j)))))).2 w.re
        change P (some j) ((w.re:ℂ)+(y j:ℂ)*I)∈_ at hW
        rwa [←hRep,heq] at hW

/-- The genuine thin target and original punctured target are
homeomorphic, hence proper class equivalence is retained exactly.
The returned homeomorphism is the explicitly constructed radial map,
not an arbitrary relabeling of geometric components. -/
theorem actual_trimmed_target_homeomorph (hY:IsOpen (physicalDomain U K))
    (hCompact:∀C:Set ℂ,IsCompact C→C⊆physicalDomain U K→∀i,Cᶜ∈physicalF U K i)
    (hy:∀i,0<y i∧y i<L.k (some i)/2)
    (hT:∀i:ZMod p,T.K i=K (phase i)∧T.B i=T.K i∪P (some (phase i)) '' S (y (phase i))∧
      frontier (T.B i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+(y (phase i):ℂ)*I)) '' Icc 0 1):
    Nonempty (physicalDomain U K≃ₜ↥(U\⋃ i:ZMod p,closure (T.B i))):=by
  have h0:trimmed H L (fun _=>0)=physicalDomain U K:=by
    ext z;exact ⟨fun hz=>hz.1,fun hz=>⟨hz,fun _ _ hw _=>hw.1⟩⟩
  have ha(e:Option (Fin p)):0≤cut y e∧cut y e<L.k e/2:=by
    cases e with
    | none=>exact ⟨le_rfl,half_pos (L.pos none)⟩
    | some j=>exact ⟨(hy j).1.le,(hy j).2⟩
  obtain ⟨E,hE,hEi⟩:=actual_low_trim_homeomorph H L hY hCompact (cut y) ha
  exact ⟨(Homeomorph.setCongr h0.symm).trans (E.trans (Homeomorph.setCongr (actual_trimmed_target_eq H L T y hy hT)))⟩

end GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses
