/- Source-only actual corrected primitive Pas. The actual same-frame
   proper-to-closed theorem consumes literal cuts and their existing
   proper homotopy, after exact frame-arch identification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCoverLabels
public import GeneralMultibrot.ActualPrimitivePseudoCoverMetrics
public import GeneralMultibrot.ActualPrimitivePseudoCoverTrace
public import GeneralMultibrot.ActualPrimitivePseudoRimPush
public import GeneralMultibrot.ActualPrimitivePseudoActualDownClosure
public import GeneralMultibrot.PrimitiveProperFromClosedHomotopy
public import GeneralMultibrot.PrimitiveRouteCrossingBridge
public import GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields
public import GeneralMultibrot.RouteTraceCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal Finset
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
open GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass GeneralMultibrot.ActualPrimitivePseudoRetainedGapActualFrame
open GeneralMultibrot.ActualPrimitivePseudoPhysicalWk GeneralMultibrot.ActualPrimitivePseudoProperClsCut
open GeneralMultibrot.ActualPrimitivePseudoActualClosedFromProper GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualPrimitivePseudoFrameChart GeneralMultibrot.ActualPrimitivePseudoFrameDeck
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.PrimitiveQuantitative (Arcs)
open GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow (udom)
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.RoutePunct
open GeneralMultibrot.ActualPrimitivePseudoPhysicalIslandEquiv GeneralMultibrot.ActualPrimitivePseudoRimPush
open GeneralMultibrot.ActualPrimitivePseudoUpperArch GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoActualDownClosure GeneralMultibrot.ActualPrimitivePseudoSmallIslandAction
open GeneralMultibrot.PrimitiveProperFromClosedHomotopy
open GeneralMultibrot.ActualPrimitivePseudoLiteralFineEndpoints
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentActions GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
open GeneralMultibrot.ActualPrimitivePseudoThinEndProjection GeneralMultibrot.PrimitiveRouteCrossingBridge
open GeneralMultibrot.ActualPrimitivePseudoFramePas GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPrimitivePseudoCoverLabels GeneralMultibrot.ActualPrimitivePseudoCoverTopo
open GeneralMultibrot.ActualPrimitivePseudoCoverMetrics GeneralMultibrot.ActualPrimitivePseudoCoverTrace
open GeneralMultibrot.ActualPrimitivePseudoCoverCrossing GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoCoverCrossingLiteral
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000
local notation "I₀"=>unitInterval
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "O₀"=>Q.O.outer
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O₀
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O₀
local notation "π₀"=>π (τ:=τ) O₀
local notation "baseX"=>commonPoint (τ:=τ) O₀
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (Rbig Q i)
local notation "r₀"=>fun j:Fin p=>Q.r (some j)
local notation "R₀"=>fun j:Fin p=>(Q.r (some j)+Q.L.k (some j))/2
local notation "H₀"=>localGroup (τ:=τ) O₀ hd
local notation "G₀"=>globalGroup (τ:=τ) O₀ hd
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {nf:ℕ}(u:Fin (nf+1)≃↥(Sheet (τ:=τ) (Q.O.outer)))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=nf) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=nf) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=nf) u
local notation "e₀"=>factDegree O₀ hd u
local notation "J₀"=>Island (G:=g₀) D₀
local notation "L₀"=>Q.W.data.Leaf×Fin e₀
variable (W:FrameData (Q.O.outer) hd u)
local instance : LocallyPathConnectedSpace X₀:=(targetOpen (τ:=τ) O₀).locallyPathConnectedSpace
local notation "gP"=>actual_frame_projection_proper O₀ hd u W
local notation "hFin"=>islands_fin (τ:=τ) O₀ hd u
local notation "hComp"=>fun z:S₀=>projection_factor (P:=π₀) (x₀:=baseX) (m:=nf) u z
local notation "AF"=>fineArch Q Ex W.projCover hFin
local notation "AC"=>actualArch O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
  Q.fineCore (actual_prepared_fine_fill Q) Q.hFr u W
variable (T:ℕ→Chart (factor (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=nf) u) (factDegree (Q.O.outer) hd u))(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) (Q.O.outer)),∃k,z∈(T k).U)(z₀:(↥(Regular (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=nf) u)))
local notation "Z₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; actualSys Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "cut₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; literalCut Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "useg₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; useg Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex)
local notation "Cthin"=>upperThin Q g₀



variable {Dmax:ℕ}(hD:d^τ≤Dmax)
local notation "BB"=>PseudoPrepared.base hd C H D A b hneq Q hD
local notation "BR"=>frameRim Q Ex u W
local notation "V"=>coverFlow Q u W T hT z₀
local notation "rawVis"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fun ℓ:L₀=>vis (fineSource Q Ex W.projCover gP) (fineTarget Q Ex W.projCover gP) (useg₀ ℓ))
local instance : MulAction G₀ S₀:=frameAct O₀ hd u
local instance : MulAction G₀ J₀:=islandAction O₀ hd u
local instance : MulAction G₀ (USeg Q g₀):=segmentAction Q u

/-- The literal measured source's starting coordinate is injective
on the positive first-hit prefix class. -/
theorem actual_cover_coord_inj(m:ℕ)(a:ℕ→ℝ)(ℓ ℓ':L₀)
    (hℓ:ℓ.1∈(BB).Long m a)(hℓ':ℓ'.1∈(BB).Long m a)(hm:1≤m)
    (h0:rawVis ℓ 0=rawVis ℓ' 0)
    (hP:(Z₀).pcls BR 1 ℓ=(Z₀).pcls BR 1 ℓ')
    (hc:(Z₀).coord BR ℓ=(Z₀).coord BR ℓ'):ℓ=ℓ':=
  RouteOrder.Sys.coord_inj (Z:=Z₀) (B:=BR)
    ((actual_long_hits Q Ex u W T hT z₀ hD m a ℓ hℓ).mono hm)
    ((actual_long_hits Q Ex u W T hT z₀ hD m a ℓ' hℓ').mono hm) hP hc

/-- Literal crossing with the physical Base, upper Flow and actual
proper segment action and Trace. All hit-index changes are confined
to the true finite source prefix. -/
theorem actual_cover_crossing(m:ℕ)(a:ℕ→ℝ)(k:ℕ)(σ:G₀)(f g₁ g₂ f' g₁' g₂':L₀)
    (hk:1≤k)(hkm:k≤m)
    (hL:∀g∈({f,g₁,g₂,f',g₁',g₂'}:Set L₀),g.1∈(BB).Long m a)
    (hD':∀g∈({f,g₁,g₂,f',g₁',g₂'}:Set L₀),GeneralMultibrot.PrimitiveWalkLossFull.JoinsDistinct (rawVis g) k)
    (hC:∀g∈({g₁,g₂}:Set L₀),∀g'∈({f}:Set L₀),
      rawVis g 0=rawVis g' 0∧∀j,1≤j→j≤m→
        rawVis g (hit (rawVis g) j)=rawVis g' (hit (rawVis g') j)∧
        (Z₀).pcls BR j g=(Z₀).pcls BR j g'∧(Z₀).lcls BR j g=(Z₀).lcls BR j g')
    (hC':∀g∈({g₁',g₂'}:Set L₀),∀g'∈({f'}:Set L₀),
      rawVis g 0=rawVis g' 0∧∀j,1≤j→j≤m→
        rawVis g (hit (rawVis g) j)=rawVis g' (hit (rawVis g') j)∧
        (Z₀).pcls BR j g=(Z₀).pcls BR j g'∧(Z₀).lcls BR j g=(Z₀).lcls BR j g')
    (h1:(Z₀).coord BR g₁<(Z₀).coord BR f)(h2:(Z₀).coord BR f<(Z₀).coord BR g₂)
    (h1':(Z₀).coord BR g₁'<(Z₀).coord BR f')(h2':(Z₀).coord BR f'<(Z₀).coord BR g₂')
    (hDis:∀g∈({g₁,g₂}:Set L₀),∀g'∈({g₁',g₂'}:Set L₀),¬∃y∈udom Q g,∃y'∈udom Q g',(letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; (V).pos) (g,y)=σ•(letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; (V).pos) (g',y'))
    (hMeet:∃y∈(BB).piece f.1 (hit (rawVis f) k-1),∃y'∈(BB).piece f'.1 (hit (rawVis f') k-1),
      (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; (V).pos) (f,y)=σ•(letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; (V).pos) (f',y')):
    let s:=useg₀ f (hit (rawVis f) k-1)
    let s':=σ•useg₀ f' (hit (rawVis f') k-1)
    (s=s'∨s=reverseClass Q g₀ W.projCover gP Ex s')∧
    (s=s'→
      (∃g'∈({g₁',g₂'}:Set L₀),Trace (fun n=>(rawVis g' n).map (σ•·)) (rawVis g₁ 0)
        (fun j=>rawVis g₁ (hit (rawVis g₁) j)) k)∨
      ∃g∈({g₁,g₂}:Set L₀),Trace (rawVis g) ((rawVis g₁' 0).map (σ•·))
        (fun j=>(rawVis g₁' (hit (rawVis g₁') j)).map (σ•·)) k):=by
  have hA(j:ℕ)(hj:1≤j)(hjk:j≤k):(Z₀).pcls BR j g₁=(Z₀).pcls BR j f∧(Z₀).pcls BR j g₂=(Z₀).pcls BR j f:=
    ⟨((hC g₁ (by simp) f (by simp)).2 j hj (hjk.trans hkm)).2.1,
      ((hC g₂ (by simp) f (by simp)).2 j hj (hjk.trans hkm)).2.1⟩
  have hA':(Z₀).lcls BR k g₁=(Z₀).lcls BR k f∧(Z₀).lcls BR k g₂=(Z₀).lcls BR k f:=
    ⟨((hC g₁ (by simp) f (by simp)).2 k hk hkm).2.2,((hC g₂ (by simp) f (by simp)).2 k hk hkm).2.2⟩
  have hB(j:ℕ)(hj:1≤j)(hjk:j≤k):(Z₀).pcls BR j g₁'=(Z₀).pcls BR j f'∧(Z₀).pcls BR j g₂'=(Z₀).pcls BR j f':=
    ⟨((hC' g₁' (by simp) f' (by simp)).2 j hj (hjk.trans hkm)).2.1,
      ((hC' g₂' (by simp) f' (by simp)).2 j hj (hjk.trans hkm)).2.1⟩
  have hB':(Z₀).lcls BR k g₁'=(Z₀).lcls BR k f'∧(Z₀).lcls BR k g₂'=(Z₀).lcls BR k f':=
    ⟨((hC' g₁' (by simp) f' (by simp)).2 k hk hkm).2.2,((hC' g₂' (by simp) f' (by simp)).2 k hk hkm).2.2⟩
  have hH(g:L₀)(hg:g∈({f,g₁,g₂,f',g₁',g₂'}:Set L₀)):(Z₀).Hits g k:=
    (actual_long_hits Q Ex u W T hT z₀ hD m a g (hL g hg)).mono hkm
  have hF:=hH f (by simp)
  have hF':=hH f' (by simp)
  have hPos:0<(Z₀).M f k:=hit_pos hk hF.ex
  have hPos':0<(Z₀).M f' k:=hit_pos hk hF'.ex
  have hn:(Z₀).M f k-1<(Z₀).len f:=by
    obtain ⟨n,hn,hN⟩:=hF
    have hM:(Z₀).M f k≤(Z₀).len f:=(hit_le hN).trans hn
    omega
  have hn':(Z₀).M f' k-1<(Z₀).len f':=by
    obtain ⟨n,hn,hN⟩:=hF'
    have hM:(Z₀).M f' k≤(Z₀).len f':=(hit_le hN).trans hn
    omega
  have hdd:∀g∈({g₁,g₂}:Set L₀),∀g'∈({g₁',g₂'}:Set L₀),∀y∈(Z₀).dom g,∀y'∈(Z₀).dom g',
      (Z₀).γ g y≠GeneralMultibrot.PrimitiveActualGaloisAction.deck (covered (τ:=τ) O₀ hd) u σ ((Z₀).γ g' y'):=by
    intro g hg g' hg' y hy y' hy' he
    exact hDis g hg g' hg' ⟨y,hy,y',hy',he⟩
  have hmeet:∃y∈Ioo ((Z₀).c f ((Z₀).M f k-1)) ((Z₀).d f ((Z₀).M f k-1)),∃y'∈Ioo ((Z₀).c f' ((Z₀).M f' k-1)) ((Z₀).d f' ((Z₀).M f' k-1)),
      (Z₀).γ f y=GeneralMultibrot.PrimitiveActualGaloisAction.deck (covered (τ:=τ) O₀ hd) u σ ((Z₀).γ f' y'):=by
    obtain ⟨y,hy,y',hy',he⟩:=hMeet
    rw[actual_hit_eq_vis Q Ex u W T hT z₀ f k hF,actual_base_piece_eq Q hD f.1 _ hn] at hy
    rw[actual_hit_eq_vis Q Ex u W T hT z₀ f' k hF',actual_base_piece_eq Q hD f'.1 _ hn'] at hy'
    refine ⟨y,?_,y',?_,he⟩
    · change y∈Ioo (c₀ Q f _) (d₀ Q f _)
      rwa[c₀_eq Q f _ hn,d₀_eq Q f _ hn]
    · change y'∈Ioo (c₀ Q f' _) (d₀ Q f' _)
      rwa[c₀_eq Q f' _ hn',d₀_eq Q f' _ hn']
  obtain ⟨hCross,hTrace⟩:=actual_crossing_core Q Ex u W T hT z₀ σ hk hA hA' hB hB' h1 h2 h1' h2' hdd hmeet
  dsimp only
  rw[actual_hit_eq_vis Q Ex u W T hT z₀ f k hF,actual_hit_eq_vis Q Ex u W T hT z₀ f' k hF']
  refine ⟨hCross,?_⟩
  intro he
  have eid (x:Option J₀) : x.map (Equiv.refl J₀) = x := by cases x <;> rfl
  rcases hTrace he with ⟨g',hg',h⟩|⟨g,hg,h⟩
  · left
    have hgL:g'∈({f,g₁,g₂,f',g₁',g₂'}:Set L₀):=by
      rcases hg' with (rfl|rfl) <;> simp
    refine ⟨g',hg',?_⟩
    simpa only [eid] using! actual_cover_trace_transfer Q Ex u W T hT z₀ g' g₁ k hk (hH g' hgL) (hH g₁ (by simp))
      (deckFineEquiv Q u σ) (Equiv.refl J₀) (by simpa only [eid] using h)
  · right
    have hgL:g∈({f,g₁,g₂,f',g₁',g₂'}:Set L₀):=by
      rcases hg with (rfl|rfl) <;> simp
    refine ⟨g,hg,?_⟩
    simpa only [eid] using! actual_cover_trace_transfer Q Ex u W T hT z₀ g g₁' k hk (hH g hgL) (hH g₁' (by simp))
      (Equiv.refl J₀) (deckFineEquiv Q u σ) (by simpa only [eid] using h)

end GeneralMultibrot.ActualPrimitivePseudoCoverCrossingLiteral
