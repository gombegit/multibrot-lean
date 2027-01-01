/- Source-only adapter for the literal Cover.topo field.
Only finite prefixes up to the genuine length are compared;
the arbitrary index fallback beyond length is never used. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFramePas
public import GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown
public import GeneralMultibrot.PrimitiveWalkLossFullB
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical Finset
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
open GeneralMultibrot.ActualPrimitivePseudoRawUpperChain GeneralMultibrot.ActualPrimitivePseudoActualArch
open GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass
open GeneralMultibrot.ActualPrimitivePseudoPhysicalWk GeneralMultibrot.ActualPrimitivePseudoLiteralFineEndpoints
open GeneralMultibrot.ActualPrimitivePseudoFramePas GeneralMultibrot.ActualPrimitivePseudoRetainedGapActualFrame
open GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoIslandDown GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualPrimitivePseudoFrameChart GeneralMultibrot.ActualPrimitivePseudoFrameDeck
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy GeneralMultibrot.ActualPrimitivePseudoFullBaseAssembly
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.PrimitivePhysicalCyclicScale hiding phase
open GeneralMultibrot.PrimitiveQuantitative (Arcs)
open GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.PrimitiveLocalGeneratorIndex GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveWalkBaseData
open GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoCoverTopo
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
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
local notation "H₀"=>localGroup (τ:=τ) O₀ hd
local notation "G₀"=>globalGroup (τ:=τ) O₀ hd
local notation "W₀"=>Q.W.data.W
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {f:ℕ}(u:Fin (f+1)≃↥(Sheet (τ:=τ) (Q.O.outer)))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=f) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=f) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=f) u
local notation "e₀"=>factDegree O₀ hd u
local notation "J₀"=>Island (G:=g₀) D₀
local notation "L₀"=>Q.W.data.Leaf×Fin e₀
variable (W:FrameData (Q.O.outer) hd u)
local instance : LocallyPathConnectedSpace X₀:=(targetOpen (τ:=τ) O₀).locallyPathConnectedSpace
local notation "gP"=>actual_frame_projection_proper O₀ hd u W
local notation "hFin"=>islands_fin (τ:=τ) O₀ hd u
local notation "hComp"=>fun z:S₀=>projection_factor (P:=π₀) (x₀:=baseX) (m:=f) u z
local notation "eqv"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fineEquiv Q Ex W.projCover)
local notation "dn"=>GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown.down O₀ hd u
local notation "src₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fineSource Q Ex W.projCover gP)
local notation "tgt₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fineTarget Q Ex W.projCover gP)
local notation "sd₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; sdown Q g₀ f₀ hComp W.Fcov W.Fproper Ex)
variable (T:ℕ→Chart (factor (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=f) u) (factDegree (Q.O.outer) hd u))(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) (Q.O.outer)),∃k,z∈(T k).U)(z₀:(↥(Regular (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=f) u)))
local notation "Z₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; actualSys Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "useg₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; useg Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex)
local notation "rawVis"=>fun ℓ:L₀=>vis src₀ tgt₀ (useg₀ ℓ)

theorem actual_fine_down_phase(I:J₀):ov (dn I)=I.1:=by
  obtain ⟨i,g,hI⟩:=actual_fine_isl_surj O₀ hd u I
  rw [←hI,GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown.actual_fine_down_isl,over_dk] <;> rfl

/-- Exact fine and enlarged down labels coincide by one true fine
point, rather than comparing phase alone. -/
theorem actual_same_down_fine_big(I:J₀):
    GeneralMultibrot.ActualPrimitivePseudoIslandDown.down Q g₀ f₀ W.projCover hComp Ex (eqv I)=dn I:=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  let z:=point D₀ I
  have hz:g₀ z∈D₀ I.1:=point_mem D₀ I
  have hFine:z∈I.2.val:=by rw [point_component];exact mem_connectedComponentIn hz
  have hBig:z∈bigIsland D₀ B₀ I:=mem_connectedComponentIn (same_mark_closure Q I.1 (subset_closure hz))
  have hLarge:z∈(eqv I).2.val:=hBig
  have hsmall:g₀ z∈small Q (eqv I).1:=hz
  rw [actual_down_small Q g₀ f₀ W.projCover W.Fcov.continuous hComp Ex (eqv I) z hLarge hsmall]
  exact actual_disk_label_of_mem Q I.1 (f₀ z) (by rw [hComp];exact hz) (dn I)
    (actual_fine_down_phase Q u I)
    (GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown.actual_fine_down_membership O₀ hd u I z hFine)

variable {Dmax:ℕ}(hD:d^τ≤Dmax)
local notation "BB"=>PseudoPrepared.base hd C H D A b hneq Q hD

/-- All upper segment source and target labels commute with the
actual Base down field, by quotient induction. -/
theorem actual_fine_uSrc_down(s:USeg Q g₀):dn (src₀ s)=(BB).sSrc (sd₀ s):=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  refine Quotient.inductionOn s (fun rep=>?_ )
  let β:=sourceRep Q g₀ f₀ hComp W.Fcov W.Fproper Ex rep
  have he:=actual_start_down Q g₀ f₀ W.projCover W.Fcov.continuous hComp Ex W.Fcov W.Fproper rep
  let I:=(eqv).symm (startIsl Q g₀ rep)
  change dn I=Q.e β.src
  rw [←actual_same_down_fine_big Q Ex u W I,show eqv I=startIsl Q g₀ rep from (eqv).apply_symm_apply _]
  exact he

theorem actual_fine_uTgt_down(s:USeg Q g₀):(tgt₀ s).map dn=(BB).sTgt (sd₀ s):=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  refine Quotient.inductionOn s (fun rep=>?_)
  let β:=sourceRep Q g₀ f₀ hComp W.Fcov W.Fproper Ex rep
  have he:=actual_end_down Q g₀ f₀ W.projCover W.Fcov.continuous hComp Ex W.Fcov W.Fproper rep
  change ((finishIsl Q g₀ rep).map (eqv).symm).map dn=β.tgt.map Q.e
  cases hE:finishIsl Q g₀ rep with
  | none=>
    rw [hE] at he
    exact he
  | some J'=>
    let I:=(eqv).symm J'
    have hdown:dn I=GeneralMultibrot.ActualPrimitivePseudoIslandDown.down Q g₀ f₀ W.projCover hComp Ex J':=by
      rw [←actual_same_down_fine_big Q Ex u W I,show eqv I=J' from (eqv).apply_symm_apply _]
    rw [hE] at he
    change some (dn I)=β.tgt.map Q.e
    rw [hdown]
    exact he

theorem actual_useg_base_down(ℓ:L₀)(n:ℕ)(hn:n<(BB).slen ℓ.1):sd₀ (useg₀ ℓ n)=(BB).seg ℓ.1 n:=
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  actual_useg_down Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex ℓ n hn

theorem rawVis_vertex_eq(ℓ:L₀)(n:ℕ)(hn:n≤(W₀ ℓ.1).n):rawVis ℓ n=(Z₀).v ℓ n:=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  cases n with
  | zero=>
    have hp:(0:ℕ)<(W₀ ℓ.1).n:=(W₀ ℓ.1).pos
    exact (vertex_src Q Ex W.projCover gP W.Fcov W.Fproper T hT hComp ℓ 0 hp).symm
  | succ n=>
    have hp:n<(W₀ ℓ.1).n:=by omega
    exact (vertex_tgt Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ n hp).symm

theorem rawVis_met_eq(ℓ:L₀)(n:ℕ)(hn:n≤(W₀ ℓ.1).n):
    met (rawVis ℓ) n=met ((Z₀).v ℓ) n:=by
  ext I
  rw [mem_met,mem_met]
  constructor
  · rintro ⟨j,hj,hI⟩
    exact ⟨j,hj,(rawVis_vertex_eq Q Ex u W T hT z₀ ℓ j (hj.trans hn)).symm.trans hI⟩
  · rintro ⟨j,hj,hI⟩
    exact ⟨j,hj,(rawVis_vertex_eq Q Ex u W T hT z₀ ℓ j (hj.trans hn)).trans hI⟩

/-- In the genuine finite prefix down of each actual upper vertex
is the lower Base vertex by exact class projection. -/
theorem rawVis_down(ℓ:L₀)(n:ℕ)(hn:n≤(BB).slen ℓ.1):
    (rawVis ℓ n).map dn=(BB).dvis ℓ.1 n:=by
  cases n with
  | zero=>
    have h0:0<(BB).slen ℓ.1:=(BB).slen_pos ℓ.1
    change some (dn (src₀ (useg₀ ℓ 0)))=some ((BB).sSrc ((BB).seg ℓ.1 0))
    exact congrArg some ((actual_fine_uSrc_down Q Ex u W hD (useg₀ ℓ 0)).trans
      (congrArg (BB).sSrc (actual_useg_base_down Q Ex u W T hT hD ℓ 0 h0)))
  | succ n=>
    have h0:n<(BB).slen ℓ.1:=by omega
    change (tgt₀ (useg₀ ℓ n)).map dn=(BB).sTgt ((BB).seg ℓ.1 n)
    rw [actual_fine_uTgt_down Q Ex u W hD,actual_useg_base_down Q Ex u W T hT hD ℓ n h0]

theorem actual_lower_met_le(ℓ:L₀)(n:ℕ)(hn:n≤(BB).slen ℓ.1):
    #(met ((BB).dvis ℓ.1) n)≤#(met ((Z₀).v ℓ) n):=by
  rw [←rawVis_met_eq Q Ex u W T hT z₀ ℓ n hn]
  apply Finset.card_le_card_of_surjOn dn
  intro Y' hY
  obtain ⟨j,hj,hV⟩:=mem_met.1 hY
  rw [←rawVis_down Q Ex u W T hT hD ℓ j (hj.trans hn)] at hV
  obtain ⟨I,hI,hEq⟩:=Option.map_eq_some_iff.mp hV
  exact ⟨I,mem_met.2 ⟨j,hj,hI⟩,hEq⟩

theorem actual_long_hits(k:ℕ)(a:ℕ→ℝ)(ℓ:L₀)(hℓ:ℓ.1∈(BB).Long k a):(Z₀).Hits ℓ k:=by
  obtain ⟨n,hn,hK⟩:=hℓ.2
  exact ⟨n,hn,hK.trans (actual_lower_met_le Q Ex u W T hT z₀ hD ℓ n hn)⟩

/-- Both minimal hit indices are equal since each is bounded by
actual length and met-sets agree throughout that range. -/
theorem actual_hit_eq_vis(ℓ:L₀)(k:ℕ)(hH:(Z₀).Hits ℓ k):
    hit (rawVis ℓ) k=(Z₀).M ℓ k:=by
  have he:∃n,k+1≤#(met ((Z₀).v ℓ) n):=hH.imp (fun _ h=>h.2)
  obtain ⟨n,hn,hK⟩:=id hH
  have hM:(Z₀).M ℓ k≤(W₀ ℓ.1).n:=(hit_le hK).trans hn
  have hCard:k+1≤#(met (rawVis ℓ) ((Z₀).M ℓ k)):=by
    rw [rawVis_met_eq Q Ex u W T hT z₀ ℓ _ hM]
    exact le_card_hit he
  have hR:hit (rawVis ℓ) k≤(Z₀).M ℓ k:=hit_le hCard
  have hf:∃n,k+1≤#(met (rawVis ℓ) n):=⟨_,hCard⟩
  have hCard':k+1≤#(met ((Z₀).v ℓ) (hit (rawVis ℓ) k)):=by
    rw [←rawVis_met_eq Q Ex u W T hT z₀ ℓ _ (hR.trans hM)]
    exact le_card_hit hf
  exact le_antisymm hR (hit_le hCard')

theorem actual_base_local_group(i:ZMod p):(BB).H i=H₀ i:=by
  change Subgroup.closure (loop (loops (τ:=τ) O₀ hd) '' {k | k<nc (loops (τ:=τ) O₀ hd)∧idx (loops (τ:=τ) O₀ hd) k=i})=_
  rw [local_image,loops_group]

/-- Literal original Cover.topo field, with its actual Base.Long,
vis, local group bound and finite sample of USeg. Only the
topological proof is replaced by actual same-frame Sys/Pas/Rim.
No claim about other Cover fields (notably crossing) is made. -/
theorem actual_cover_topo(k:ℕ)(a:ℕ→ℝ)(I₀:J₀)(hTrace:Fin k→Option J₀)
    (P':Finset L₀)(V:Finset J₀)(E:Finset (USeg Q g₀))(R:ℕ)
    (hD':∀I∈V,Nat.card ((BB).H ((BB).ov (dn I)))≤R)
    (hP:∀ℓ∈P',ℓ.1∈(BB).Long k a∧rawVis ℓ 0=some I₀∧
      (∀j:Fin k,rawVis ℓ (hit (rawVis ℓ) (j+1))=hTrace j)∧
      met (rawVis ℓ) (hit (rawVis ℓ) k)⊆V∧
      ∀n<hit (rawVis ℓ) k,useg₀ ℓ n∈E)
    (r:ℕ)(hr:1≤r)(hrk:r≤k):
    #(P'.image ((Z₀).pcls (frameRim Q Ex u W) r))≤GeneralMultibrot.RouteOrder.actualTraceClassBound R τ #V #E∧
      #(P'.image ((Z₀).lcls (frameRim Q Ex u W) r))≤GeneralMultibrot.RouteOrder.actualTraceClassBound R τ #V #E:=by
  apply actual_frame_trace_bound Q Ex u W T hT z₀ k I₀ hTrace P' V E R
  · intro I hI
    have hh:=hD' I hI
    change Nat.card ((BB).H (ov (dn I)))≤R at hh
    rw [actual_fine_down_phase Q u I,actual_base_local_group Q hD] at hh
    exact hh
  · intro ℓ hℓ
    have hH:=actual_long_hits Q Ex u W T hT z₀ hD k a ℓ (hP ℓ hℓ).1
    obtain ⟨n,hn,hK⟩:=id hH
    have hM:(Z₀).M ℓ k≤(W₀ ℓ.1).n:=(hit_le hK).trans hn
    have hEq:=actual_hit_eq_vis Q Ex u W T hT z₀ ℓ k hH
    refine ⟨hH,?_,?_,?_,?_⟩
    · rw [←rawVis_vertex_eq Q Ex u W T hT z₀ ℓ 0 (Nat.zero_le _)]
      exact (hP ℓ hℓ).2.1
    · intro j
      have hH':(Z₀).Hits ℓ (j+1):=hH.mono j.isLt
      obtain ⟨n',hn',hK'⟩:=id hH'
      have hM':(Z₀).M ℓ (j+1)≤(W₀ ℓ.1).n:=(hit_le hK').trans hn'
      have he':=actual_hit_eq_vis Q Ex u W T hT z₀ ℓ (j+1) hH'
      rw [←rawVis_vertex_eq Q Ex u W T hT z₀ ℓ _ hM',←he']
      exact (hP ℓ hℓ).2.2.1 j
    · rw [←rawVis_met_eq Q Ex u W T hT z₀ ℓ _ hM,←hEq]
      exact (hP ℓ hℓ).2.2.2.1
    · intro t ht
      exact (hP ℓ hℓ).2.2.2.2 t (by rwa [hEq])
  · exact hr
  · exact hrk

end GeneralMultibrot.ActualPrimitivePseudoCoverTopo
