/- All deck-translated model proper paths are nonlinked when
their literal completed physical traces are disjoint OR equal.
Repicking one coherent point per actual ordinary side preserves
this exact nonlink. No width lower bound in the model is used.
Reconstructed source awaiting fresh validation. -/
module
public import GeneralMultibrot.ActualALSameTraceLift
public import GeneralMultibrot.ActualALMarkedGeodesicPromotion

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALMarkedGeodesicPromotion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3500000

theorem actual_AL_HP_trace_boundary_pair {a b c d:ℝ}(γ:Path (a:ℂ) (b:ℂ))(η:Path (c:ℂ) (d:ℂ))
    (hab:a≠b)(hcd:c≠d)(hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP)(hη:∀t∈Ioo (0:I) 1,η t∈upperHP)
    (hEq:γ '' Ioo (0:I) 1=η '' Ioo (0:I) 1):HPEndsSame a b c d:=by
  have hClosure(δ:C(I,ℂ)):closure (δ '' Ioo (0:I) 1)=range δ:=by
    apply subset_antisymm
    · exact closure_minimal (image_subset_range _ _) (isCompact_range δ.continuous).isClosed
    · rintro z ⟨t,rfl⟩
      have ht:t∈closure (Ioo (0:I) 1):=by rw [closure_Ioo (by norm_num:(0:I)≠1)];exact ⟨unitInterval.nonneg _,unitInterval.le_one _⟩
      exact mem_closure_image δ.continuous.continuousAt ht
  have hRange:range γ=range η:=by
    calc range γ=closure (γ '' Ioo (0:I) 1):=(hClosure γ.toContinuousMap).symm
      _=closure (η '' Ioo (0:I) 1):=congrArg closure hEq
      _=range η:=hClosure η.toContinuousMap
  have hEnd(x:ℝ)(hx:(x:ℂ)∈range γ):x=c∨x=d:=by
    obtain ⟨t,ht⟩:=show (x:ℂ)∈range η from hRange ▸ hx
    by_cases ht0:t=0
    · left;rw [ht0,η.source] at ht;exact Complex.ofReal_injective ht.symm
    by_cases ht1:t=1
    · right;rw [ht1,η.target] at ht;exact Complex.ofReal_injective ht.symm
    have ht':t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm ht0),lt_of_le_of_ne (unitInterval.le_one t) ht1⟩
    have hI:=hη t ht'
    rw [ht] at hI
    exact False.elim (by simpa [upperHP] using hI)
  have ha:a=c∨a=d:=hEnd a ⟨0,γ.source⟩
  have hb:b=c∨b=d:=hEnd b ⟨1,γ.target⟩
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact False.elim (hab (ha.trans hb.symm))
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact False.elim (hab (ha.trans hb.symm))

theorem actual_AL_HP_path_inj_from_physical {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(base:ι){x y:ℝ}(u:Path (x:ℂ) (y:ℂ))(hxy:x≠y)
    (hu:∀t∈Ioo (0:I) 1,u t∈upperHP)(γ:C(I,ℂ))(hγI:InjOn γ (Ioo (0:I) 1))
    (hPhys:∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (u t)=γ t):Injective u:=by
  intro s t he
  have hEnd(w:I):w∈Ioo (0:I) 1∨w=0∨w=1:=by
    by_cases h0:w=0
    · exact Or.inr (Or.inl h0)
    by_cases h1:w=1
    · exact Or.inr (Or.inr h1)
    exact Or.inl ⟨lt_of_le_of_ne (unitInterval.nonneg w) (Ne.symm h0),lt_of_le_of_ne (unitInterval.le_one w) h1⟩
  rcases hEnd s with hs|hs|hs <;> rcases hEnd t with ht|ht|ht
  · exact hγI hs ht (by rw [←hPhys s hs,←hPhys t ht,he])
  · subst t;have h:=hu s hs;rw [he,u.source] at h;exact False.elim (by simpa [upperHP] using h)
  · subst t;have h:=hu s hs;rw [he,u.target] at h;exact False.elim (by simpa [upperHP] using h)
  · subst s;have h:=hu t ht;rw [←he,u.source] at h;exact False.elim (by simpa [upperHP] using h)
  · exact hs.trans ht.symm
  · subst s;subst t;rw [u.source,u.target] at he;exact False.elim (hxy (Complex.ofReal_injective he))
  · subst s;have h:=hu t ht;rw [←he,u.target] at h;exact False.elim (by simpa [upperHP] using h)
  · subst s;subst t;rw [u.target,u.source] at he;exact False.elim (hxy (Complex.ofReal_injective he.symm))
  · exact hs.trans ht.symm

/-- Repicking does not create linking, in either orientation. -/
theorem actual_AL_picked_nonlink_any {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}
    (Q:OrdinarySidePick S₀)(A B C D:LiftedHPSide H S₀ base)
    {x y u v:ℝ}(hx:x∈A.ideal)(hy:y∈B.ideal)(hu:u∈C.ideal)(hv:v∈D.ideal)
    (hAB:A.picked Q≠B.picked Q)(hCD:C.picked Q≠D.picked Q)(hN:HPNonlinked x y u v):
    HPNonlinked (A.picked Q) (B.picked Q) (C.picked Q) (D.picked Q):=by
  rcases lt_or_gt_of_ne hAB with hA|hA <;> rcases lt_or_gt_of_ne hCD with hC|hC
  · exact actual_picked_nonlink_from_proper_witnesses Q A B C D hx hy hu hv hA hC hN
  · have hN':HPNonlinked x y v u:=by simpa [HPNonlinked,min_comm,max_comm] using hN
    simpa [HPNonlinked,min_comm,max_comm] using actual_picked_nonlink_from_proper_witnesses Q A B D C hx hy hv hu hA hC hN'
  · have hN':HPNonlinked y x u v:=by simpa [HPNonlinked,min_comm,max_comm] using hN
    simpa [HPNonlinked,min_comm,max_comm] using actual_picked_nonlink_from_proper_witnesses Q B A C D hy hx hu hv hA hC hN'
  · have hN':HPNonlinked y x v u:=by simpa [HPNonlinked,min_comm,max_comm] using hN
    simpa [HPNonlinked,min_comm,max_comm] using actual_picked_nonlink_from_proper_witnesses Q B A D C hy hx hv hu hA hC hN'

/-- Any actual deck-translated member of the uncompressed model
proper family is nonlinked with the other, after the exact
same chosen ordinary mark selection. Equal physical traces
are handled by actual lift equality, not discarded as duplicates. -/
theorem actual_AL_marked_pair_deck_nonlink {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){S₀:MarkedSidePartition ι}{base:ι}
    (Q:OrdinarySidePick S₀)(A B C E:LiftedHPSide H S₀ base)
    (hAB:Disjoint A.ideal B.ideal)(hCE:Disjoint C.ideal E.ideal)
    {x y u v:ℝ}(hx:x∈A.ideal)(hy:y∈B.ideal)(hu:u∈C.ideal)(hv:v∈E.ideal)
    (α:Path (x:ℂ) (y:ℂ))(β:Path (u:ℂ) (v:ℂ))
    (hα:∀t∈Ioo (0:I) 1,α t∈upperHP)(hβ:∀t∈Ioo (0:I) 1,β t∈upperHP)
    (γ η:C(I,ℂ))(hγI:InjOn γ (Ioo (0:I) 1))(hηI:InjOn η (Ioo (0:I) 1))
    (hγ0:γ 0∉Y)(hγ1:γ 1∉Y)(hη0:η 0∉Y)(hη1:η 1∉Y)
    (hγ:∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (α t)=γ t)
    (hη:∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (β t)=η t)
    (hDis:Disjoint (γ '' Ioo (0:I) 1) (η '' Ioo (0:I) 1)∨γ '' Ioo (0:I) 1=η '' Ioo (0:I) 1)
    (D:HPDeck (P base) (h base)):
    HPNonlinked (D.phase (A.picked Q)) (D.phase (B.picked Q)) (C.picked Q) (E.picked Q):=by
  have hxy:x≠y:=fun e=>disjoint_left.1 hAB hx (e.symm ▸ hy)
  have huv:u≠v:=fun e=>disjoint_left.1 hCE hu (e.symm ▸ hv)
  have hαI:=actual_AL_HP_path_inj_from_physical H base α hxy hα γ hγI hγ
  have hβI:=actual_AL_HP_path_inj_from_physical H base β huv hβ η hηI hη
  have hMark(Z:LiftedHPSide H S₀ base)(z:ℝ)(hz:z∈Z.ideal):
      D.c*z+D.d≠0∧D.phase z∈(Z.transport D.L).ideal:=by
    obtain ⟨s,hs,rfl⟩:=hz
    have e:=hpEndMark_deck_eq H Z.L D.L D.M s
    exact ⟨e.1,⟨s,hs,e.2⟩⟩
  have hX:=hMark A x hx
  have hY:=hMark B y hy
  obtain ⟨α',hα'I,hα',hαEq⟩:=D.actual_map_proper_HP_path hX.1 hY.1 α hαI hα
  have hγ':∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (α' t)=γ t:=by
    intro t ht
    rw [hαEq]
    exact (D.preserves (H.pos _) (hα t ht)).trans (hγ t ht)
  have hN:HPNonlinked (D.phase x) (D.phase y) u v:=by
    rcases hDis with hd|he
    · apply actual_HP_nonlink_of_disjoint_paths α' β hα'I hβI hα' hβ
      rw [disjoint_left]
      rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
      exact disjoint_left.1 hd ⟨s,hs,rfl⟩ ⟨t,ht,
        (hη t ht).symm.trans ((congrArg (physicalHP (P base) (h base)) he).trans (hγ' s hs))⟩
    · rcases actual_AL_equal_projected_trace_lifts H base α' β hα' hβ γ η hγI hηI hγ0 hγ1 hη0 hη1 hγ' hη he with hd|he'
      · exact actual_HP_nonlink_of_disjoint_paths α' β hα'I hβI hα' hβ hd
      · have hEnds:=actual_AL_HP_trace_boundary_pair α' β (D.phase_ne hxy hX.1 hY.1) huv hα' hβ he'
        rcases hEnds with ⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [HPNonlinked,h1,h2,min_comm,max_comm]
  have hPAB:A.picked Q≠B.picked Q:=fun e=>disjoint_left.1 hAB (A.picked_mem Q) (e.symm ▸ B.picked_mem Q)
  have hPCE:C.picked Q≠E.picked Q:=fun e=>disjoint_left.1 hCE (C.picked_mem Q) (e.symm ▸ E.picked_mem Q)
  have hRepicked:(A.transport D.L).picked Q≠(B.transport D.L).picked Q:=by
    rw [A.picked_transport Q D.L D.M,B.picked_transport Q D.L D.M]
    exact D.phase_ne hPAB (HPDeck.phase_den (A.pickedPoint Q) D) (HPDeck.phase_den (B.pickedPoint Q) D)
  have hNew:=actual_AL_picked_nonlink_any Q (A.transport D.L) (B.transport D.L) C E
    hX.2 hY.2 hu hv hRepicked hPCE hN
  rwa [A.picked_transport Q D.L D.M,B.picked_transport Q D.L D.M] at hNew

end GeneralMultibrot.ActualALMeasuredSelection
