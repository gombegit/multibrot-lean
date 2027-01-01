/-
Explicit finite-sheet bounds for actual iterates, including
critical fibers. Composition uses a genuine fiber embedding,
not a product of merely asserted degrees.
-/
module
public import GeneralMultibrot.ActualKLCastleReturnExtension
public import GeneralMultibrot.ActualKLRelativeTravelTimes

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.ActualShieldedChildBranch
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCommonFirstKingdomItinerary GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLFiberTelescope
set_option maxHeartbeats 5000000

/-- All fibers, including ramified values, admit actual finite
labels. The bound cannot be vacuous via Nat.card of an infinite set. -/
def FiberBound (F:ℂ→ℂ) (U V:Set ℂ) (D:ℕ):Prop :=
  ∀w∈V,Nonempty ({z:ℂ//z∈U∧F z=w} ↪ Fin D)

theorem FiberBound.mapsTo_mono {F:ℂ→ℂ} {U U' V V':Set ℂ} {D:ℕ}
    (h:FiberBound F U V D) (hU:U'⊆U) (hV:V'⊆V):FiberBound F U' V' D:=by
  intro w hw
  obtain ⟨e⟩:=h w (hV hw)
  let e':{z:ℂ//z∈U'∧F z=w} ↪ {z:ℂ//z∈U∧F z=w}:=
    ⟨fun z=>⟨z.1,hU z.2.1,z.2.2⟩,fun x y h=>Subtype.ext (congrArg (fun z:{z:ℂ//z∈U∧F z=w}=>z.1) h)⟩
  exact ⟨e'.trans e⟩

theorem FiberBound.comp {F G:ℂ→ℂ} {U V W:Set ℂ} {D E:ℕ}
    (hMap:MapsTo F U V) (hF:FiberBound F U V D) (hG:FiberBound G V W E):
    FiberBound (G∘F) U W (E*D):=by
  intro w hw
  classical
  obtain ⟨eG⟩:=hG w hw
  let Q:={y:ℂ//y∈V∧G y=w}
  let A(q:Q):= {z:ℂ//z∈U∧F z=q.1}
  let eF(q:Q):A q ↪ Fin D:=Classical.choice (hF q.1 q.2.1)
  let q(z:{z:ℂ//z∈U∧(G∘F) z=w}):Q:=⟨F z.1,hMap z.2.1,z.2.2⟩
  let toSigma(z:{z:ℂ//z∈U∧(G∘F) z=w}):Σ b:Q,A b:=⟨q z,⟨z.1,z.2.1,rfl⟩⟩
  have hSigma:Injective toSigma:=by
    intro x y he
    exact Subtype.ext (congrArg (fun u:Σ b:Q,A b=>u.2.1) he)
  let code(z:Σ b:Q,A b):Fin E×Fin D:=(eG z.1,eF z.1 z.2)
  have hCode:Injective code:=by
    rintro ⟨p,x⟩ ⟨q,y⟩ h
    have he:p=q:=eG.injective (congrArg Prod.fst h)
    subst q
    have hxy:x=y:=(eF p).injective (congrArg Prod.snd h)
    subst y
    rfl
  exact ⟨((⟨toSigma,hSigma⟩ : _ ↪ Σ b:Q,A b).trans (⟨code,hCode⟩ : _ ↪ Fin E×Fin D)).trans
    finProdFinEquiv.toEmbedding⟩

theorem FiberBound.card_le {F:ℂ→ℂ} {U V:Set ℂ} {D:ℕ} (h:FiberBound F U V D)
    {w:ℂ} (hw:w∈V):Nat.card {z:ℂ//z∈U∧F z=w}≤D:=by
  obtain ⟨e⟩:=h w hw
  simpa using Nat.card_le_card_of_injective e e.injective

theorem actual_shielded_child_all_fiber_bound {d n r:ℕ} (hd:2≤d) (hr:0 < r)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hSkipTab:∀i:ℕ,0 < i→i < r→criticalOrbit d c i∉centralPiece hd c b R (n+1+r-i)):
    MapsTo ((criticalIter d c)^[r]) (centralPiece hd c b R (n+1+r)) (centralPiece hd c b R (n+1))∧
    FiberBound ((criticalIter d c)^[r]) (centralPiece hd c b R (n+1+r)) (centralPiece hd c b R (n+1)) d:=by
  obtain ⟨L,hV,hU,hComp,_,hVb,hVf,hSkip,_,_,_,hDeg⟩:=
    actual_shielded_central_child_branch hd hr hc hb hR hShield hRet hSkipTab
  rw [←hU,←hV]
  refine ⟨L.maps,?_⟩
  intro w hw
  by_cases he:w=criticalOrbit d c r
  · have h0:(0:ℂ)∈L.U:=by
      rw [hU]
      exact mem_connectedComponentIn (by simpa only [criticalOrbit_zero] using
        (actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR 0 (n+1+r)))
    have hUnique:∀z∈L.U,(criticalIter d c)^[r] z=criticalOrbit d c r→z=0:=by
      intro z hz hez
      exact critical_return_fiber_unique hd c hr L.Vopen hVb hVf (L.maps h0) (hComp ▸ hSkip) z (hComp ▸ hz) hez
    let e:{z:ℂ//z∈L.U∧(criticalIter d c)^[r] z=w} ↪ Fin d:=
      ⟨fun _=>⟨0,by omega⟩,fun x y _=>Subtype.ext ((hUnique x.1 x.2.1 (x.2.2.trans he)).trans
        (hUnique y.1 y.2.1 (y.2.2.trans he)).symm)⟩
    exact ⟨e⟩
  · have hCard:=hDeg w hw he
    letI : Finite {z:ℂ//z∈L.U∧(criticalIter d c)^[r] z=w}:=Nat.finite_of_card_ne_zero (by rw [hCard];omega)
    letI := Fintype.ofFinite {z:ℂ//z∈L.U∧(criticalIter d c)^[r] z=w}
    have hN:Fintype.card {z:ℂ//z∈L.U∧(criticalIter d c)^[r] z=w}=d:=by rw [←Nat.card_eq_fintype_card,hCard]
    let e:=Fintype.equivFin {z:ℂ//z∈L.U∧(criticalIter d c)^[r] z=w}
    exact ⟨⟨fun z=>⟨(e z).1,(e z).2.trans_le hN.le⟩,
      fun x y heq=>e.injective (Fin.ext (congrArg (fun a:Fin d=>a.1) heq))⟩⟩

/-- Every true extension chain whose successive enlarged sources
map into the preceding enlarged target has the correct product
degree on the actual pulled-back domains. -/
theorem actual_kl_telescope_fiber_bound {d:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R)
    (depth enlargement time:ℕ→ℕ)
    (hE:∀i,enlargement i≤depth i)
    (hD:∀i,depth (i+1)=depth i+time i)
    (hExtD:∀i,enlargement (i+1)≤enlargement i+time i)
    (hHit:∀i,criticalOrbit d c (time i)∈centralPiece hd c b R (depth i))
    (hExt:∀i,FiberBound ((criticalIter d c)^[time i])
      (centralPiece hd c b R (enlargement i+time i))
      (centralPiece hd c b R (enlargement i)) d):
    ∃travel:ℕ→ℕ,travel 0=0∧(∀i,travel (i+1)=travel i+time i)∧
      ∀i:ℕ,enlargement i≤enlargement 0+travel i∧enlargement 0+travel i≤depth i∧
      MapsTo ((criticalIter d c)^[travel i]) (centralPiece hd c b R (enlargement 0+travel i))
        (centralPiece hd c b R (enlargement 0))∧
      FiberBound ((criticalIter d c)^[travel i]) (centralPiece hd c b R (enlargement 0+travel i))
        (centralPiece hd c b R (enlargement 0)) (d^i):=by
  let travel:ℕ→ℕ:=Nat.rec 0 (fun i t=>t+time i)
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  refine ⟨travel,rfl,fun _=>rfl,?_⟩
  intro i
  induction i with
  | zero =>
    refine ⟨by simp [travel],by simpa [travel] using hE 0,?_,?_⟩
    · simpa [travel] using (mapsTo_id (s:=Y (enlargement 0)))
    · intro w hw
      have e:{z:ℂ//z∈Y (enlargement 0+travel 0)∧f^[travel 0] z=w} ↪ Fin (d^0):=
        ⟨fun _=>⟨0,by simp⟩,fun x y _=>Subtype.ext (by
          have hx:x.1=w:=by simpa [travel,f] using x.2.2
          have hy:y.1=w:=by simpa [travel,f] using y.2.2
          exact hx.trans hy.symm)⟩
      exact ⟨e⟩
  | succ i ih =>
    obtain ⟨hLow,hHigh,hMap,hF⟩:=ih
    have hT:travel (i+1)=travel i+time i:=rfl
    have hL:enlargement (i+1)≤enlargement 0+travel (i+1):=by rw [hT];have:=hExtD i;omega
    have hH:enlargement 0+travel (i+1)≤depth (i+1):=by rw [hT,hD];omega
    let S:=Y (enlargement 0+travel i+time i)
    let V:=Y (enlargement 0+travel i)
    have hcHit:criticalOrbit d c (time i)∈V:=hAnti hHigh (hHit i)
    have hB:=connectedComponentIn_subset _ _ hcHit
    have hComp:=actual_depth_component_iterate_preimage hd hc.1 (A:=actualLandedPhases d hd c b)
      (fun u hu=>hu.1) R (enlargement 0+travel i) (time i) (z:=0) hB
    have hEq:S=connectedComponentIn (f^[time i] ⁻¹' V) 0:=by
      have he:V=connectedComponentIn (puzzleRegion hd c (pulledPhases d (enlargement 0+travel i)
          (actualLandedPhases d hd c b)) (R/(d:ℝ)^(enlargement 0+travel i))) (criticalOrbit d c (time i)):=
        connectedComponentIn_eq hcHit
      rw [he]
      exact hComp.symm
    have hMapS:MapsTo (f^[time i]) S V:=by rw [hEq];exact connectedComponentIn_subset _ _
    have hBoundS:FiberBound (f^[time i]) S V d:=
      (hExt i).mapsTo_mono (hAnti (by omega)) (hAnti hLow)
    have hMapTot:MapsTo (f^[travel i]∘f^[time i]) S (Y (enlargement 0)):=hMap.comp hMapS
    have hBoundTot:=hBoundS.comp hMapS hF
    refine ⟨hL,hH,?_,?_⟩
    · simpa only [hT,Nat.add_assoc,iterate_add,f,S,V,Y] using hMapTot
    · simpa only [hT,Nat.add_assoc,iterate_add,pow_succ,f,S,V,Y] using hBoundTot

end GeneralMultibrot.ActualKLFiberTelescope
