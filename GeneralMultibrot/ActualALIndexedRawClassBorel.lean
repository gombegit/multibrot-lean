/- Original marked maximal initial lifts, all actual chart indices and
all selected rational window strata. One measurable null exception
per chart, with finite transverse sum; same literal raw class events
are then Borel on the cleaned original label set. -/
module
public import GeneralMultibrot.ActualALPhysicalCleanOrdinalBorel
public import GeneralMultibrot.ActualALRationalStratumGlue
public import GeneralMultibrot.ActualALContactDataPullback
public import GeneralMultibrot.ActualALEscapeExtraCleanLabels
public import GeneralMultibrot.ActualALIndexedEscapeWindows
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped unitInterval
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualALWindowCutChoice
open GeneralMultibrot.ActualALRawContactRead GeneralMultibrot.ActualALEscapeWindowRegistry
open GeneralMultibrot.ActualALPhysicalCleanOrdinalBorel GeneralMultibrot.ActualALContactDataPullback
open GeneralMultibrot.ActualALRationalStratumGlue
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualALIndexedRawClassBorel
set_option maxHeartbeats 2400000
local notation "J₀"=> ((Ioo (0:ℝ) 1) : Type _)
theorem actual_indexed_raw_class_borel
    {m n cN:ℕ}{W:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D:Set ℂ}
    (L:∀i,MarkedInitialLift (W i) (q i) f D)
    (hInj:∀i,InjOn (q i) (Bx (W i)))
    (A:Arch ℂ (Option (Fin n)))(Prim:Finset (Fin n))(hAW:A.W=D)
    (Γ:Fin cN→ℝ→ℂ)(hΓ:∀i u,ContDiffAt ℝ 1 (Γ i) u)
    (hSep:∀i j u v,u∈Ioo (0:ℝ) 1→v∈Ioo (0:ℝ) 1→Γ i u=Γ j v→i=j∧u=v)
    (hBoundary:∀z∈A.W,(∃i,z∈Γ i '' Icc 0 1)↔∃i,z∈A.isle i\A.intr i):
    ∃E:Fin m→Set ℝ,(∀i,MeasurableSet (E i))∧(∀i,volume (E i)=0)∧
      ∀{S:Set (Fin m×ℝ)},MeasurableSet S→(∀z∈S,z.2∉E z.1)→
      ∀(u:ℕ→ℚ×ℚ)(k:S→ℕ),Measurable k→
      ∀(D₀:FullContacts A Prim (Λ:=S))(C:ContactData A (Λ:=S))(a b:S→ℕ),
      (∀x,firstPred A Prim D₀ (b x) x)→(∀x,lastPred A Prim D₀ b (a x) x)→
      C.N=(fun x=>b x-a x)→C.t=(fun i x=>D₀.t (a x+i) x)→C.g=D₀.g→
      (∀z:S,D₀.l z=((u (k z)).1:ℝ)∧D₀.r z=((u (k z)).2:ℝ))→
      (∀z:S,∀t∈Icc (D₀.l z) (D₀.r z),linePt z.val.2 t∈(L z.val.1).Good)→
      (∀(z:S) (t:ℝ),D₀.g z t=(L z.val.1).endpoint (linePt z.val.2 t))→
      (∀z:S,(∃i∈Prim,D₀.g z (D₀.l z)∈A.intr (some i))∧D₀.g z (D₀.r z)∈A.intr none)→
      let X:Set ℂ:=(A.Wᶜ∪⋃i,A.isle i)ᶜ
      ∀(β:∀j z,z∈free A C j→J₀→↥X),
      (∀j z hz v,(β j z hz v:ℂ)=C.g z (C.t j z+(v:ℝ)*(C.t (j+1) z-C.t j z)))→
      ∀{p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
        {Q:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
        (Hs:Sys (physicalDomain U K) (physicalF U K) Q h)(Ls:LowSystem Hs)
        (F:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) Q h)
        (G:↥X→physicalDomain U K),IsProperMap G→
      (∀j,MeasurableSet {z:S|∃hz:z∈free A C j,PTriv (β j z hz)})∧
      ∀j (α:Arc Q h),MeasurableSet {z:S|∃hz:z∈free A C j,
        ∃P:MarkedPath (Y:=physicalDomain U K) α,P.path=G∘β j z hz}:=by
  classical
  have hI(i:Fin m):InjOn (L i).endpoint (L i).Good:=by
    have hO:=(L i).actual_partial_lift_open_holomorphic
    intro z hz w hw he
    apply hInj i (hO.2.1 hz) (hO.2.1 hw)
    rw [←((L i).endpoint_maps_eq hz).2,←((L i).endpoint_maps_eq hw).2,he]
  have hA(i:Fin m):MapsTo (L i).endpoint (L i).Good A.W:=by
    intro z hz
    rw [hAW]
    exact ((L i).endpoint_maps_eq hz).1
  choose E hEm hEn hLocal using fun i=>
    actual_physical_clean_ordinal_borel A Prim
      (L i).actual_partial_lift_open_holomorphic.1
      (L i).actual_partial_lift_open_holomorphic.2.2.1
      (hI i) (hA i) Γ hΓ hSep hBoundary
  refine ⟨E,hEm,hEn,?_⟩
  intro S hS hClean u k hk D₀ C a b hFirst hLast hN ht hg hWin hSlab hEval hShoulder X β hβ
  intro p U K Q h Hs Ls F Ex G hG
  have hEach(v:Fin m×ℕ):
      (∀j,MeasurableSet (Subtype.val '' {x:realStratum k v|
        ∃hx:stratumLift k v x∈free A C j,PTriv (β j (stratumLift k v x) hx)}))∧
      ∀j (α:Arc Q h),MeasurableSet (Subtype.val '' {x:realStratum k v|
        ∃hx:stratumLift k v x∈free A C j,
          ∃P:MarkedPath (Y:=physicalDomain U K) α,P.path=G∘β j (stratumLift k v x) hx}):=by
    let B:=realStratum k v
    let φ:B→S:=stratumLift k v
    have hφ:Measurable φ:=stratumLift_measurable k v
    have hKey(x:B):k (φ x)=v.2:=stratumLift_key k v x
    have hBC:B⊆(E v.1)ᶜ:=by
      intro x hx
      exact hClean (φ ⟨x,hx⟩).val (φ ⟨x,hx⟩).property
    let D':=pullFull A Prim φ hφ D₀
    let C':=pullTrim A φ hφ C
    let a':B→ℕ:=a∘φ
    let b':B→ℕ:=b∘φ
    have hF':∀x,firstPred A Prim D' (b' x) x:=fun x=>hFirst (φ x)
    have hL':∀x,lastPred A Prim D' b' (a' x) x:=fun x=>hLast (φ x)
    have hN':C'.N=(fun x=>b' x-a' x):=funext fun x=>congrFun hN (φ x)
    have ht':C'.t=(fun j x=>D'.t (a' x+j) x):=funext fun j=>funext fun x=>congrFun (congrFun ht j) (φ x)
    have hg':C'.g=D'.g:=funext fun x=>congrFun hg (φ x)
    let β':∀j x,x∈free A C' j→J₀→↥X:=fun j x hx=>β j (φ x) hx
    have hRes:=hLocal v.1 (realStratum_measurable hS k hk v) hBC D' C' a' b' hF' hL' hN' ht' hg'
      ((u v.2).1:ℝ) ((u v.2).2:ℝ)
      (fun x=>by have hh:=hWin (φ x);change D'.l x=_∧D'.r x=_;simpa [D',pullFull,φ,hKey x] using hh)
      (fun x t ht=>by
        have hh:=hWin (φ x)
        have ht':t∈Icc (D₀.l (φ x)) (D₀.r (φ x)):=by rw [hh.1,hh.2,hKey x];exact ht
        exact hSlab (φ x) t ht')
      (fun x t=>hEval (φ x) t)
      (fun x=>by
        have hh:=hShoulder (φ x)
        rw [(hWin (φ x)).1,(hWin (φ x)).2,hKey x] at hh
        exact hh)
      β' (fun j x hx t=>hβ j (φ x) hx t)
      Hs Ls F Ex G hG
    exact hRes
  exact ⟨fun j=>actual_rational_stratum_event_glue hS k _ (fun v=>(hEach v).1 j),
    fun j α=>actual_rational_stratum_event_glue hS k _ (fun v=>(hEach v).2 j α)⟩
end GeneralMultibrot.ActualALIndexedRawClassBorel
