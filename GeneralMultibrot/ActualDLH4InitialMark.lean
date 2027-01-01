/- Actual original H4 starting mark of the literal earlier source
prefix. Use the very original marked canonical vertical lift,
not an unrelated representative. The exact real old coordinate
is pinned through the true common-cap EndTransport, and the
whole completed old strip lift keeps that coordinate. -/
module
public import GeneralMultibrot.ActualDLH4SelectedBaseMarks
public import GeneralMultibrot.ActualDLH4TerminalMark
public import GeneralMultibrot.ActualDLPhysicalContactLabel
public import GeneralMultibrot.CanonicalActualOneHoleAccessLift

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2100000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Initial physical access has the exact local real mark determined
by a specified actual global low lift with equal projections.
Works for MULTI-hole original global AF and one-hole local ring. -/
theorem actual_H4_mark_of_open_access
    {U K Y:Set ℂ}{N:Filter ℂ}{P f:ℂ→ℂ}{h:ℝ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (H:AF Y N P h)(Es:EndTransport A.P P f A.h h)
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K)
    {ζ:ℝ→ℂ}(ζm:MapsTo ζ Ipar (S h)){u:ℝ}
    (ζL:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ)))
    (hPhys:∀t∈Ipar,f (Γ.extend t)=P (ζ t)):
    ∃x:ℝ,Es.k x=u∧Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x)):=by
  obtain ⟨q₀,hq₀,hPhase⟩:=actual_completed_gap_start_phase A.exteriorPair hK Γ hp (fun t ht=>(hΓ t ht).2)
  obtain ⟨v,hv⟩:=RA.axisPhase_onto_sphere hq₀
  have hPhase':Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase v)):=hv.symm ▸ hPhase
  have hΓm:MapsTo Γ.extend Ipar (U\K):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact hΓ _ ht
  obtain ⟨ξ,ξc,ξm,ξP,ξL⟩:=actual_fine_gap_lift_from_ordinary_mark A.exteriorPair (hU.sdiff hK.isClosed)
    (fun _ hz=>hz.2) A.chart.af RA v Γ.continuous_extend.continuousOn hΓm hPhase'
  let α:ℝ→ℝ→ℂ:=fun _ t=>Es.T (ξ t)
  let β:ℝ→ℝ→ℂ:=fun _ t=>ζ t
  have hα:∀x:ℝ,Tendsto (α x) (𝓝[>] (0:ℝ)) (𝓝 (Es.k v:ℂ)):=fun _=>(Es.low _).comp ξL
  have hβ:∀x:ℝ,Tendsto (β x) (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ)):=fun _=>ζL
  have hP:∀x,∀ᶠ t:ℝ in 𝓝[>] 0,α x t∈S h∧β x t∈S h∧P (α x t)=P (β x t):=by
    intro x
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    refine ⟨Es.m (ξm ht),ζm ht,?_⟩
    change P (Es.T (ξ t))=P (ζ t)
    rw [Es.c _ (ξm ht),ξP _ ht,hPhys _ ht]
  obtain ⟨j,hj⟩:=actual_low_AF_real_deck H (p:=fun _=>Es.k v) (q:=fun _=>u) continuous_const continuous_const hα hβ hP
  let x:ℝ:=v-(j:ℝ)
  have hDeck:Es.k x=Es.k v-(j:ℝ):=by
    dsimp [x]
    simpa [sub_eq_add_neg] using actual_real_return_integer_period (D:=1) (ν:=Es.k)
      (by simpa using Es.kp) v (-j)
  have he:RA.axisPhase v=RA.axisPhase x:=RA.axisPhase_fibers.mpr ⟨-j,by dsimp [x];push_cast;ring⟩
  exact ⟨x,by rw [hDeck,hj 0];ring,he ▸ hPhase'⟩

/-- Actual smooth completed mixed old-strip lift starts at the
prescribed lifted ordinary mark of its physical first endpoint.
Its second endpoint has the exact actual mixed contact label. -/
theorem actual_H4_pinned_complete_old_strip {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hq:q∈T)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K)
    {x:ℝ}(hOrd:Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x))):
    ∃g:ℝ→ℂ,Continuous g∧DifferentiableOn ℝ g Ipar∧MapsTo g Ipar (S A.h)∧
      (∀t∈Ipar,A.P (g t)=Γ.extend t)∧g 0=(x:ℂ)∧
      ∃y:ℝ,MixedContactLabel (T:=T) A RA y (g 1):=by
  obtain ⟨g,gc,gd,gm,ge,hpK,_,hqK,hqU⟩:=actual_mixed_completed_strip_lift hU hK A RA Γ
    (hTU (hKT hp)) (hTU hq) Γd hΓ
  obtain ⟨u,hu⟩:=hpK hp
  obtain ⟨v,hv,hvL⟩:=actual_one_hole_access_lift_lower_limit A.exteriorPair
    (show U\K⊆Kᶜ from fun _ hz=>hz.2) A.chart.af RA A.fibers Γd.continuousOn gc.continuousOn gm ge
    (RA.axisPhase_norm x) hOrd
  have hgu:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ)):=by
    rw [←hu]
    exact gc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have huv:u=v:=Complex.ofReal_injective (tendsto_nhds_unique hgu (hvL.mono_right nhdsWithin_le_nhds))
  have hPhase:RA.axisPhase u=RA.axisPhase x:=huv ▸ hv
  obtain ⟨n,hn⟩:=RA.axisPhase_fibers.mp hPhase
  let g':ℝ→ℂ:=fun t=>g t+(n:ℂ)
  have g'c:Continuous g':=gc.add continuous_const
  have g'd:DifferentiableOn ℝ g' Ipar:=gd.add_const _
  have g'm:MapsTo g' Ipar (S A.h):=fun t ht=>add_mem (gm ht) n
  have g'e:∀t∈Ipar,A.P (g' t)=Γ.extend t:=fun t ht=>(A.chart.af.per (gm ht) n).trans (ge _ ht)
  have g'0:g' 0=(x:ℂ):=by dsimp [g'];rw [hu,hn];push_cast;ring
  refine ⟨g',g'c,g'd,g'm,g'e,g'0,?_⟩
  by_cases h:q∈K
  · obtain ⟨y,hy⟩:=hqK h
    exact ⟨y+n,Or.inl (by dsimp [g'];rw [hy];push_cast;ring)⟩
  · obtain ⟨hz,he⟩:=hqU h
    have hm:g' 1∈S A.h:=add_mem hz n
    have he':A.P (g' 1)=q:=(A.chart.af.per hz n).trans he
    exact actual_physical_contact_label hU hK A RA hRegions hm (he'.symm ▸ ⟨hq,h⟩)

/-- Actual initial mark and smooth full old-strip lift for the
literal earlier source prefix of an original core vertical.
The queried initial ideal mark is the SAME mark of the original
canonical chart and the exact old local physical source lift. -/
theorem actual_H4_initial_mark_from_core_vertical {κ:Type*}
    {Y:Set ℂ}{N:κ→Filter ℂ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}{HT:Sys Y N Q k}{b:Arc Q k}
    (M:MarkedFlower HT b){U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {f:ℂ→ℂ}(Es:EndTransport A.P (Q b.e) f A.h (k b.e))
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {x s:ℝ}(hx:x∈Ioo 0 (M.R.W-2))(hs:s∈Ipar)
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hq:q∈T)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K)
    (hPhys:∀t∈Ipar,f (Γ.extend t)=Q b.e (M.R.Φ (linePt x (s*t)+1))):
    ∃u v:ℝ,M.lower u=x+1∧Es.k v=u∧
      ∃g:ℝ→ℂ,Continuous g∧DifferentiableOn ℝ g Ipar∧MapsTo g Ipar (S A.h)∧
      (∀t∈Ipar,A.P (g t)=Γ.extend t)∧g 0=(v:ℂ)∧
      ∃y:ℝ,MixedContactLabel (T:=T) A RA y (g 1):=by
  obtain ⟨u,hu,hL⟩:=actual_marked_lower_at_rect_position M
    (show x+1∈Ioo 0 M.R.W from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  let ζ:ℝ→ℂ:=fun t=>M.R.Φ (linePt x (s*t)+1)
  have ζm:MapsTo ζ Ipar (S (k b.e)):=by
    intro t ht
    apply M.R.q.m
    have hst:s*t∈Ipar:=⟨mul_pos hs.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hs.1).trans_le (by simpa using hs.2.le)⟩
    change (linePt x (s*t)+1).re∈Ioo 0 M.R.W∧(linePt x (s*t)+1).im∈Ipar
    simpa [linePt] using And.intro (show x+1∈Ioo 0 M.R.W from ⟨by linarith [hx.1],by linarith [hx.2]⟩) hst
  have ζL:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ)):=by
    apply ((hL.mono_right nhdsWithin_le_nhds).comp (actual_positive_scale_lower_nhds hs.1)).congr
    intro t
    dsimp [ζ]
    congr 1
    simp [linePt]
    ring
  obtain ⟨v,hv,hOrd⟩:=actual_H4_mark_of_open_access hU hK A RA (HT.af b.e) Es Γ hp hΓ ζm ζL hPhys
  obtain ⟨g,gc,gd,gm,ge,g0,y,hy⟩:=actual_H4_pinned_complete_old_strip hU hK hTU hKT A RA hRegions Γ hp hq Γd hΓ hOrd
  exact ⟨u,v,hu,hv,g,gc,gd,gm,ge,g0,y,hy⟩

end GeneralMultibrot.ActualDLRealAttachment
