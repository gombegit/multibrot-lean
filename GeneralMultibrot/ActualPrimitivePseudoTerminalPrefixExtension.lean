/- Source-only corrected terminal-prefix extension. The last retained
edge of a primitive measured leaf may end at a genuine primary disk,
not at the outer escape. That terminal physical point belongs to the
same indexed Borel lift. No additional covering lift is selected. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoLiteralPrefixLift
public import GeneralMultibrot.RouteFirstHits
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical unitInterval ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoIndexedLift GeneralMultibrot.ActualPrimitivePseudoLiteralPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoVerticalInitialSamples GeneralMultibrot.ActualPrimitivePseudoLiftRowContinuity
open GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField GeneralMultibrot.ActualPrimitivePseudoCountableCharts
open GeneralMultibrot.ActualPrimitivePseudoLiftFlowMeasureTransport GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitivePseudoTerminalPrefixExtension
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
local notation "Uₙ"=>F₀ ⁻¹' U
local notation "Leaf"=>Q.W.data.Leaf

/-- The last terminal label is that of the *same* certified physical leaf. -/
def terminalInner (ℓ:Leaf):Prop:=∃j:Fin Q.q₀,(Q.W.cert ℓ).W.tgt (lastIdx (Q.W.cert ℓ))=some j

theorem actual_terminal_physical_mark (ℓ:Leaf):
    Q.W.data.g ℓ (stop Q ℓ)∈endBoundary Uₙ (fun i:Fin Q.q₀=>closure (Q.e i).val)
      ((Q.W.cert ℓ).W.tgt (lastIdx (Q.W.cert ℓ))):=by
  let W:=(Q.W.cert ℓ).W
  let j:=lastIdx (Q.W.cert ℓ)
  let G:=W.seg j
  have he:G.γ 1=Q.W.data.g ℓ (stop Q ℓ):=by
    calc
      _=Q.W.data.g ℓ (W.left j+(1:ℝ)*(W.right j-W.left j)):=by simpa using G.eq (1:unitInterval)
      _=_:=by congr 1;change W.left j+1*(W.right j-W.left j)=W.right j;ring
  rw [←he]
  exact G.finish

/-- A genuine inner terminal lies in the actual regular source, even
at the final right height which was excluded from the open prefix. -/
theorem actual_inner_terminal_regular (ℓ:Leaf)(hInner:terminalInner Q ℓ):
    Q.W.data.g ℓ (stop Q ℓ)∈E₀:=by
  obtain ⟨j,hj⟩:=hInner
  have hMark:=actual_terminal_physical_mark Q ℓ
  rw [hj] at hMark
  change Q.W.data.g ℓ (stop Q ℓ)∈closure (Q.e j).val at hMark
  exact ⟨Q.Cs.sub j hMark,Q.W.avoid ℓ _ (stop_bounds Q ℓ)⟩

/-- The outer terminal is genuinely outside the regular source; it
cannot be treated as an interior point of its covering domain. -/
theorem actual_outer_terminal_not_regular (ℓ:Leaf)
    (hNone:(Q.W.cert ℓ).W.tgt (lastIdx (Q.W.cert ℓ))=none):
    Q.W.data.g ℓ (stop Q ℓ)∉E₀:=by
  intro hz
  have hMark:=actual_terminal_physical_mark Q ℓ
  rw [hNone] at hMark
  change Q.W.data.g ℓ (stop Q ℓ)∈Uₙᶜ at hMark
  exact hMark hz.1

/-- Keep the old open prefix in every case, including the actual
last right height only for an inner terminal. -/
def extendedHeight (ℓ:Leaf):Set ℝ:={t|0<t∧(t<stop Q ℓ∨t=stop Q ℓ∧terminalInner Q ℓ)}

theorem actual_extended_height_nonempty (ℓ:Leaf):(extendedHeight Q ℓ).Nonempty:=
  ⟨stop Q ℓ/2,half_pos (stop_bounds Q ℓ).1,Or.inl (half_lt_self (stop_bounds Q ℓ).1)⟩

theorem actual_extended_prefix_regular (ℓ:Leaf){t:ℝ}(ht:t∈extendedHeight Q ℓ):
    Q.W.data.g ℓ t∈E₀:=by
  rcases ht.2 with hs|⟨rfl,hInner⟩
  · exact actual_prefix_mem Q ℓ t ⟨ht.1,hs⟩
  · exact actual_inner_terminal_regular Q ℓ hInner

/-- The endpoint also belongs to the *initial* vertical component,
not just the regular rectangle point set. Its entire earlier
vertical physical path is available to the very same Borel lift. -/
theorem actual_extended_prefix_xy (ℓ:Leaf)(t:ℝ)(ht:t∈extendedHeight Q ℓ):
    xy Q (Q.W.coord ℓ) t∈
      initialDomain (rectangleDomain Q (idx Q (Q.W.coord ℓ))):=by
  apply actual_prefix_in_initial_domain _ ht.1
  intro s hs
  have hS:s∈extendedHeight Q ℓ:=by
    refine ⟨hs.1,?_⟩
    rcases ht.2 with hlt|⟨he,hIn⟩
    · exact Or.inl (hs.2.trans_lt hlt)
    · rw [he] at hs
      rcases lt_or_eq_of_le hs.2 with hlt|he'
      · exact Or.inl hlt
      · exact Or.inr ⟨he',hIn⟩
  have hs1:s<1:=by
    rcases hS.2 with hlt|⟨he,_⟩
    · exact hlt.trans (stop_bounds Q ℓ).2
    · exact he ▸ (stop_bounds Q ℓ).2
  refine ⟨actual_xy_in_rect Q (Q.W.coord ℓ) ⟨hs.1,hs1⟩,?_⟩
  change D.q (idx Q (Q.W.coord ℓ)) (planePoint (xy Q (Q.W.coord ℓ) s))∈E₀
  rw [actual_xy_leaf,Q.W.coord.symm_apply_apply]
  exact actual_extended_prefix_regular Q ℓ hS

/-- If the first hit is at the final retained index, its vertex is
some genuine upper island (not the outer failure label). Its actual
downstairs terminal label must consequently be inner. -/
theorem actual_hit_at_terminal_inner (ℓ:Leaf){ι:Type}(v:ℕ→Option ι)(down:ι→Fin Q.q₀)
    {k:ℕ}(hk:1≤k)
    (hHits:∃n≤(Q.W.cert ℓ).W.n,k+1≤(GeneralMultibrot.RouteFirstHits.met v n).card)
    (hHit:GeneralMultibrot.RouteFirstHits.hit v k=(Q.W.cert ℓ).W.n)
    (hEnd:(v (Q.W.cert ℓ).W.n).map down=(Q.W.cert ℓ).W.tgt (lastIdx (Q.W.cert ℓ))):
    terminalInner Q ℓ:=by
  obtain ⟨ii,hI,_⟩:=GeneralMultibrot.RouteFirstHits.hit_new hk (hHits.imp fun _ h=>h.2)
  rw [hHit] at hI
  rw [hI,Option.map_some] at hEnd
  exact ⟨down ii,hEnd.symm⟩

/-- Every closed first-hit prefix is inside the extended height domain.
A strict earlier hit uses only the old open prefix; the final hit is
allowed only by its literal inner terminal label. -/
theorem actual_first_hit_window (ℓ:Leaf){n:ℕ}(hn:0<n)(hN:n≤(Q.W.cert ℓ).W.n)
    (hInner:n=(Q.W.cert ℓ).W.n→terminalInner Q ℓ):
    Icc ((Q.W.cert ℓ).W.left ⟨0,(Q.W.cert ℓ).W.pos⟩)
      ((Q.W.cert ℓ).W.right ⟨n-1,by omega⟩)⊆extendedHeight Q ℓ:=by
  let W:=(Q.W.cert ℓ).W
  change n≤W.n at hN
  let j:Fin W.n:=⟨n-1,by omega⟩
  let k:=lastIdx (Q.W.cert ℓ)
  intro t ht
  refine ⟨((W.bounds ⟨0,W.pos⟩).1).trans_le ht.1,?_⟩
  rcases lt_or_eq_of_le hN with hlt|he
  · have hjk:j<k:=by change n-1<W.n-1;omega
    have hR:(W.right j)<stop Q ℓ:=
      (W.order j k hjk).trans_lt (W.bounds k).2.1
    exact Or.inl (ht.2.trans_lt hR)
  · have hk:j=k:=by apply Fin.ext;change n-1=W.n-1;omega
    have hT:t≤stop Q ℓ:=by
      change t≤W.right k
      rw [←hk]
      exact ht.2
    rcases lt_or_eq_of_le hT with hlt|he'
    · exact Or.inl hlt
    · exact Or.inr ⟨he',hInner he⟩

variable {Y:Type}[TopologicalSpace Y][PolishSpace Y][MeasurableSpace Y][BorelSpace Y]
variable {F:Y→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)
variable (ℓ:Q.W.data.Leaf×Fin e)

/-- The seed, chosen chart family, and each sheet label here are
literally the original actualField, including the newly justified
inner endpoint. -/
def extendedPrefix:C(extendedHeight Q ℓ.1,Y):=by
  let j:=idx Q (Q.W.coord ℓ.1)
  let x:ℝ:=(Q.W.coord ℓ.1).val.2
  let L(t:extendedHeight Q ℓ.1):Y:=actualField Q hF T hT ⟨((j,ℓ.2),(x,t.val)),
    actual_extended_prefix_xy Q ℓ.1 t.val t.property⟩
  refine ⟨L,?_⟩
  exact actual_row_global_lift_continuous hF (rectangleDomain Q j) (sourceMap Q j) T hT
    (rectangle_domain_open Q j) ℓ.2 x (actual_extended_height_nonempty Q ℓ.1)
    (fun t ht=>actual_extended_prefix_xy Q ℓ.1 t ht)

theorem actual_extended_prefix_same (t:Ioo (0:ℝ) (stop Q ℓ.1)):
    extendedPrefix Q hF T hT ℓ ⟨t.val,t.property.1,Or.inl t.property.2⟩=
      literalPrefix Q hF T hT ℓ t:=rfl

theorem actual_extended_prefix_factor (t:extendedHeight Q ℓ.1):
    (F (extendedPrefix Q hF T hT ℓ t):ℂ)=Q.W.data.g ℓ.1 t.val:=by
  change (F (actualField Q hF T hT _)).val=_
  rw [actual_field_projection]
  exact (actual_xy_leaf Q (Q.W.coord ℓ.1) t.val).trans
    (congrArg (fun L=>Q.W.data.g L t.val) (Q.W.coord.symm_apply_apply ℓ.1))

theorem actual_extended_prefix_udom (t:extendedHeight Q ℓ.1):t.val∈udom Q ℓ:=by
  have he:split (m:=m) (e:=e) (transverseCoord Q ℓ,t.val)=
    ((idx Q (Q.W.coord ℓ.1),ℓ.2),xy Q (Q.W.coord ℓ.1) t.val):=by
    simp [split,transverseCoord,actualUpCoord,merge,idx,xy]
  change split (m:=m) (e:=e) (transverseCoord Q ℓ,t.val)∈domain (n:=e) (rectangleDomain Q)
  rw [he]
  exact actual_extended_prefix_xy Q ℓ.1 t.val t.property

variable {G:Y→ℂ}(hG:Continuous G)(hComp:∀z,G z=((criticalIter d c∘φ)^[τ*p]) (F z).val)
variable (hLoc:∀z:Y,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure Y}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩G⁻¹'{y}).encard:ℝ≥0∞))
include hG hComp hLoc hA in
/-- The same Flow position is defined at every extended height,
including the actual inner terminal. -/
theorem actual_extended_prefix_flow (z₀:Y)(t:extendedHeight Q ℓ.1):
    extendedPrefix Q hF T hT ℓ t=(uflow Q hF T hT hG hComp hLoc hA z₀).pos (ℓ,t.val):=by
  rw [position_on_domain Q hF T hT hG hComp hLoc hA z₀ ℓ t.val (actual_extended_prefix_udom Q ℓ t)]
  simp only [extendedPrefix,GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow.lift,split,transverseCoord,actualUpCoord,merge,Equiv.apply_symm_apply,idx,xy]
  rfl

end GeneralMultibrot.ActualPrimitivePseudoTerminalPrefixExtension
