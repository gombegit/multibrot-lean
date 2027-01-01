/- Concrete selection of four true disjoint comparison leaves and
actual two-System route compatibility. This is the physical support
form of KL's trimmed little-rectangle overlap law, without defining
auxiliary rectangle widths. -/
module
public import GeneralMultibrot.ActualMatchedRouteOverlap
public import GeneralMultibrot.ActualFourClosedBufferLeaves
public import GeneralMultibrot.ActualTerminalSupportPlane
public import GeneralMultibrot.ActualSelectedRouteBuffers

@[expose] public section
noncomputable section
open Set Function MeasureTheory Complex
open scoped ENNReal
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualFullHarmonicRoutePartition GeneralMultibrot.ActualRouteFlanks
open GeneralMultibrot.ActualMatchedRouteOverlap GeneralMultibrot.ActualFourClosedBufferLeaves
open GeneralMultibrot.ActualClosedHarmonicOverlap GeneralMultibrot.ActualPlanarMeasuredRouteCells
open GeneralMultibrot.ActualTerminalSupportPlane (terminalSupport)
open GeneralMultibrot.ActualMeasuredAnnularLeaves GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPlanarHarmonicSys (closedLeaf)
open GeneralMultibrot.ActualPlanarLevelArch GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualClosedHarmonicStrip GeneralMultibrot.ParametricWidth
namespace GeneralMultibrot.ActualBufferedRouteOverlap
set_option maxHeartbeats 10000000

variable {Isl:Type} {A:Arch ℂ Isl}

/-- One true measured route cell with its actual retained core and
width-5 boundary buffers. -/
structure BufferedCell (Z:Sys A Λ) (B:Rim A) {V K:Set ℂ} (C:RingCoordinates V K) (R J:Isl) where
  k:ℕ
  pos:1≤k
  I:Fin k→Isl
  Q:Fin k→Set Λ×Set Λ
  left:Set Λ
  right:Set Λ
  core:Set Λ
  left_mem:left⊆routeCell Z B k I Q
  right_mem:right⊆routeCell Z B k I Q
  core_mem:core⊆routeCell Z B k I Q
  left_meas:MeasurableSet left
  right_meas:MeasurableSet right
  core_meas:MeasurableSet core
  left_right:Disjoint left right
  left_width:width volume (measuredLeaves C (physicalAngles left))=5
  right_width:width volume (measuredLeaves C (physicalAngles right))=5
  union_width:width volume (measuredLeaves C (physicalAngles (left∪right)))=10
  order : ∀ a ∈ left, ∀ b ∈ right, ∀ f ∈ core, Z.coord B a < Z.coord B f ∧ Z.coord B f < Z.coord B b
  starts : ∀ x ∈ routeCell Z B k I Q, Z.v x 0=some R
  ends : ∀ x ∈ routeCell Z B k I Q, Z.v x (Z.M x k)=some J


/-- Construct true measured buffered cell from a genuine wide marked
route class. The exact retained loss and seam exclusion are returned
separately for later aggregate width accounting. -/
theorem actual_bufferedCell_exists {Z:Sys A Λ} {B:Rim A} {V K:Set ℂ} (C:RingCoordinates V K)
    {R J:Isl} (κ:B.Cir R) (hSt:Measurable Z.st) (hRing:∀x,Z.st x∈range (B.ring R κ).c)
    (hDom:∀x,Z.c x 0∈Z.dom x) {k:ℕ} (hk:1≤k) (I:Fin k→Isl) (Q:Fin k→Set Λ×Set Λ)
    (hMeas:MeasurableSet (routeCell Z B k I Q))
    (hR:∀x,Z.v x 0=some R) (hJ:∀x,Z.v x (Z.len x)=some J)
    (hNo:∀x n,n<Z.len x→Z.v x n≠some J)
    (hWide:12<(width volume (measuredLeaves C (physicalAngles (routeCell Z B k I Q)))).toReal):
    ∃D:BufferedCell Z B C R J,D.k=k∧(∀x∈D.core,0<(x:ℝ))∧
      (width volume (measuredLeaves C (physicalAngles D.core))).toReal=
        (width volume (measuredLeaves C (physicalAngles (routeCell Z B k I Q)))).toReal-12:=by
  obtain ⟨L,T,F,hLm,hTm,hFm,hLS,hTS,hFS,hL0,hT0,hF0,hD,hL5,hT5,h10,hCore,hOrder⟩:=
    GeneralMultibrot.ActualSelectedRouteBuffers.actual_selected_route_buffers Z B κ hSt hRing hDom C
      (routeCell Z B k I Q) hMeas hWide
  have hEnd(x:Λ)(hx:x∈routeCell Z B k I Q):Z.v x (Z.M x k)=some J:=by
    rw [actual_route_full_last_hit hx hk (hJ x) (hNo x)]
    exact hJ x
  let D:BufferedCell Z B C R J:=
    ⟨k,hk,I,Q,L,T,F,hLS,hTS,hFS,hLm,hTm,hFm,hD,hL5,hT5,h10,hOrder,(fun x _=>hR x),hEnd⟩
  exact ⟨D,rfl,hF0,hCore⟩

/-- Actual selected core and the true two flanks give the geometric
flanked-route datum. -/
theorem bufferedCell_flank {Z:Sys A Λ} {B:Rim A} {V K:Set ℂ} {C:RingCoordinates V K} {R J:Isl}
    (D:BufferedCell Z B C R J) {f a b:Λ} (hf:f∈D.core) (ha:a∈D.left) (hb:b∈D.right):
    ActualFlankedRoute Z B R J D.k f a b:=by
  have hO:=D.order a ha b hb f hf
  have hA:=D.left_mem ha
  have hB:=D.right_mem hb
  exact ⟨D.pos,(fun i hi hik=>actual_route_cell_flank (D.core_mem hf) hA hB hO.1 hO.2 hi hik),
    D.starts a hA,D.starts b hB,D.ends a hA,D.ends b hB⟩

/-- Any genuine leaf in the marked cell has its literal prescribed
first-hit roof label. -/
theorem bufferedCell_label {Z:Sys A Λ} {B:Rim A} {V K:Set ℂ} {C:RingCoordinates V K} {R J:Isl}
    (D:BufferedCell Z B C R J) {x:Λ} (hx:x∈routeCell Z B D.k D.I D.Q) {i:ℕ} (hi:1≤ i) (hik:i≤D.k):
    Z.v x (Z.M x i)=some (D.I ⟨i-1,by omega⟩):=by
  have H:=hx.1.2.2 ⟨i-1,by omega⟩
  simpa [Nat.sub_add_cancel hi] using H

/-- Literal physical angle of a selected buffer is represented by a
true corresponding subtype leaf. -/
theorem actual_physical_angle_mem {E:Set Λ} {a:ℝ} (ha:a∈physicalAngles E):
    ∃x∈E,(x:ℝ)=a:=by
  obtain ⟨x,hx,he⟩:=ha
  exact ⟨x,hx.1,he⟩

/-- Two actual retained terminal supports, from any two true target
annuli, can intersect with matched roofs only at the same column.
For first columns the outer start forces the roof match. For equal
full heights genuine target labels must moreover coincide. -/
theorem actual_buffered_terminal_support_overlap {V K K':Set ℂ} (hV:TauCeti.IsJordanDomain V)
    (E:LevelDisk K) (E':LevelDisk K') (hNest:closure K⊆V) (hNest':closure K'⊆V)
    (hDis:K=K'∨Disjoint (closure K) (closure K'))
    {C:RingCoordinates V (closure K)} {C':RingCoordinates V (closure K')}
    {F F':ℂ→ℂ} (hFc:ContinuousOn F (closedStrip C.h)) (hF'c:ContinuousOn F' (closedStrip C'.h))
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h))
    (hF'E:EqOn F' (fun z=>C'.P (I*z)) (verticalStrip C'.h))
    {Z W:Sys A Λ} {B B':Rim A} {R J J':Isl}
    (hγ:∀x t,Z.γ x t=closedLeaf F C.h x t) (hγ':∀x t,W.γ x t=closedLeaf F' C'.h x t)
    (hDom:∀x,Z.dom x=Icc 0 C.h) (hDom':∀x,W.dom x=Icc 0 C'.h)
    (D:BufferedCell Z B C R J) (D':BufferedCell W B' C' R J')
    {i j:ℕ} (hi:1≤ i) (hik:i≤D.k) (hj:1≤j) (hjl:j≤D'.k)
    (hEither:D.I ⟨i-1,by omega⟩=D'.I ⟨j-1,by omega⟩∨(i=1∧j=1))
    (hOverlap:(terminalSupport Z D.core i∩terminalSupport W D'.core j).Nonempty):
    i=j∧D.I ⟨i-1,by omega⟩=D'.I ⟨j-1,by omega⟩∧(D.k=D'.k→J=J'):=by
  obtain ⟨z,⟨f,hf,t,ht,he⟩,⟨f',hf',u,hu,he'⟩⟩:=hOverlap
  have hUA:physicalAngles (D.left∪D.right)=physicalAngles D.left∪physicalAngles D.right:=by
    unfold physicalAngles;rw [union_inter_distrib_right,image_union]
  obtain ⟨al,hal,ar,har,bl,hbl,br,hbr,_,_,hll,hlr,hrl,hrr⟩:=
    actual_four_closed_buffer_leaves hV E E' hNest hNest' hDis C C' hFc hF'c hFE hF'E
      (physicalAngles D.left) (physicalAngles D.right) (physicalAngles D'.left) (physicalAngles D'.right)
      (physicalAngles_open _) (physicalAngles_open _) (physicalAngles_open _) (physicalAngles_open _)
      (physicalAngles_measurable _ D.left_meas) (physicalAngles_measurable _ D.right_meas)
      (physicalAngles_measurable _ D'.left_meas) (physicalAngles_measurable _ D'.right_meas)
      (physicalAngles_disjoint D.left_right) (physicalAngles_disjoint D'.left_right)
      D.left_width D.right_width (hUA ▸ D.union_width) D'.left_width D'.right_width
  obtain ⟨a,ha,hA⟩:=actual_physical_angle_mem hal
  obtain ⟨b,hb,hB⟩:=actual_physical_angle_mem har
  obtain ⟨c,hc,hC⟩:=actual_physical_angle_mem hbl
  obtain ⟨d,hd,hD⟩:=actual_physical_angle_mem hbr
  have hZ(x:Λ)(t:ℝ)(ht:t∈Z.dom x):Z.γ x t∈closedHarmonicLeaf F C.h x:=⟨t,hDom x ▸ ht,(hγ x t).symm⟩
  have hW(x:Λ)(t:ℝ)(ht:t∈W.dom x):W.γ x t∈closedHarmonicLeaf F' C'.h x:=⟨t,hDom' x ▸ ht,(hγ' x t).symm⟩
  have hSep:SeparatedFlanks Z W a b c d:=by
    intro g hg h hh t ht u hu he
    have hz:=hZ g t ht
    have hw:=hW h u hu
    have hG:g=a∨g=b:=by simpa using hg
    have hH:h=c∨h=d:=by simpa using hh
    rcases hG with rfl|rfl <;> rcases hH with rfl|rfl
    · exact disjoint_left.1 hll (hA ▸ hz) (he.symm ▸ (hC ▸ hw))
    · exact disjoint_left.1 hlr (hA ▸ hz) (he.symm ▸ (hD ▸ hw))
    · exact disjoint_left.1 hrl (hB ▸ hz) (he.symm ▸ (hC ▸ hw))
    · exact disjoint_left.1 hrr (hB ▸ hz) (he.symm ▸ (hD ▸ hw))
  have hL:=bufferedCell_label D (D.left_mem ha) hi hik
  have hL':=bufferedCell_label D' (D'.left_mem hc) hj hjl
  have hEither':Z.v a (Z.M a i)=W.v c (W.M c j)∨(i=1∧j=1):=hEither.imp (fun he=>hL.trans ((congrArg some he).trans hL'.symm)) id
  obtain ⟨hij,hRoof,hTarget⟩:=actual_two_system_terminal_overlap (bufferedCell_flank D hf ha hb)
    (bufferedCell_flank D' hf' hc hd) hSep hi hik hj hjl hEither' ht hu (he.trans he'.symm)
  exact ⟨hij,Option.some.inj (hL.symm.trans (hRoof.trans hL')),hTarget⟩

end GeneralMultibrot.ActualBufferedRouteOverlap
