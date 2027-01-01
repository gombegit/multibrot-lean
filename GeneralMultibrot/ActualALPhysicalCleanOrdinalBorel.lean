/- Direct analytic source of the local raw ordinal block. The null
set belongs to the actual contour chart. Every fixed rational
shoulder stratum lies in the same chart and has shoulders strictly
in island interiors. Exact contour coverage both ways is essential.
-/
module
public import GeneralMultibrot.ActualALCleanRegularChartAtlasFinite
public import GeneralMultibrot.ActualALFixedWindowOrdinalAtlas
public import GeneralMultibrot.ActualALTrimmedRawLocalBlock
public import GeneralMultibrot.ActualALRawOrdinalClassBorel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped unitInterval
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualALWindowCutChoice
open GeneralMultibrot.ActualALRawContactRead GeneralMultibrot.ActualALCompactContactRegistry
open GeneralMultibrot.ActualALCleanRegularChartAtlasFinite
open GeneralMultibrot.ActualALFixedWindowOrdinalAtlas
open GeneralMultibrot.ActualALTrimmedRawLocalBlock
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.ActualALRawOrdinalClassBorel
namespace GeneralMultibrot.ActualALPhysicalCleanOrdinalBorel
set_option maxHeartbeats 2200000
local notation "J₀"=> ((Ioo (0:ℝ) 1) : Type _)

theorem actual_physical_clean_ordinal_borel {n m:ℕ}
    (A:Arch ℂ (Option (Fin n)))(Prim:Finset (Fin n))
    {O:Set ℂ}{q:ℂ→ℂ}(hO:IsOpen O)(hq:DifferentiableOn ℂ q O)(hInj:InjOn q O)
    (hA:MapsTo q O A.W)
    (Γ:Fin m→ℝ→ℂ)(hΓ:∀i u,ContDiffAt ℝ 1 (Γ i) u)
    (hSep:∀i j u v,u∈Ioo (0:ℝ) 1→v∈Ioo (0:ℝ) 1→Γ i u=Γ j v→i=j∧u=v)
    (hBoundary:∀z∈A.W,(∃i,z∈Γ i '' Icc 0 1)↔∃i,z∈A.isle i\A.intr i):
    ∃E:Set ℝ,MeasurableSet E∧volume E=0∧
      ∀{B:Set ℝ},MeasurableSet B→B⊆Eᶜ→
      ∀(D:FullContacts A Prim (Λ:=B))(C:ContactData A (Λ:=B))
      (a b:B→ℕ),
      (∀x,firstPred A Prim D (b x) x)→(∀x,lastPred A Prim D b (a x) x)→
      C.N=(fun x=>b x-a x)→C.t=(fun i x=>D.t (a x+i) x)→C.g=D.g→
      ∀l r:ℝ,
      (∀x:B,D.l x=l∧D.r x=r)→
      (∀x:B,∀t∈Icc l r,(x.val:ℂ)+(t:ℂ)*Complex.I∈O)→
      (∀(x:B) (t:ℝ),D.g x t=q ((x.val:ℂ)+(t:ℂ)*Complex.I))→
      (∀x:B,(∃i∈Prim,D.g x l∈A.intr (some i))∧D.g x r∈A.intr none)→
      let X:Set ℂ:=(A.Wᶜ∪⋃i,A.isle i)ᶜ
      ∀(β:∀k x,x∈free A C k→J₀→↥X),
      (∀k x hx u,(β k x hx u:ℂ)=C.g x (C.t k x+(u:ℝ)*(C.t (k+1) x-C.t k x)))→
      ∀{p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
        {Q:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
        (Hs:Sys (physicalDomain U K) (physicalF U K) Q h)(Ls:LowSystem Hs)
        (F:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) Q h)
        (G:↥X→physicalDomain U K),IsProperMap G→
      (∀k,MeasurableSet (Subtype.val '' {x:B|∃hx:x∈free A C k,PTriv (β k x hx)}))∧
      ∀k (α:Arc Q h),MeasurableSet (Subtype.val '' {x:B|∃hx:x∈free A C k,
        ∃P:MarkedPath (Y:=physicalDomain U K) α,P.path=G∘β k x hx}):=by
  classical
  obtain ⟨E,hEm,hEn,hAtlas⟩:=actual_clean_regular_chart_atlas_finite hO hq hInj Γ hΓ hSep
  refine ⟨E,hEm,hEn,?_⟩
  intro B hB hClean D C a b hFirst hLast hN ht hg l r hWin hSlab hEval hShoulder X β hβ
  intro p U K Q h Hs Ls F Ex G hG
  have hFree:∀k x,x∈free A C k↔k<C.N x∧C.g x ((C.t k x+C.t (k+1) x)/2)∈X:=by
    intro k x
    constructor
    · intro hx
      refine ⟨hx.1,?_⟩
      have hk:k<C.N x:=hx.1
      have hlt:=C.order x hk.le hk (by omega:k<k+1)
      have hk':k<b x-a x:=by rw [←congrFun hN x];exact hk
      have hLo:=D.exact x (a x+k) (by
        have hh: a x<b x:=(hLast x).1
        have hB':b x<D.N x:=(hFirst x).1
        omega)
      have hHi:=D.exact x (a x+k+1) (by
        have hh:a x<b x:=(hLast x).1
        have hB':b x<D.N x:=(hFirst x).1
        omega)
      have hYL:=hLo.1.1
      have hYR:=hHi.1.2
      rw [(hWin x).1] at hYL
      rw [(hWin x).2] at hYR
      have hM:(C.t k x+C.t (k+1) x)/2∈Icc l r:=by
        simp only [ht] at hlt ⊢
        rw [show a x+(k+1)=a x+k+1 by omega]
        rw [show a x+(k+1)=a x+k+1 by omega] at hlt
        constructor <;> linarith
      change ¬C.g x ((C.t k x+C.t (k+1) x)/2)∈(A.Wᶜ∪⋃i,A.isle i)
      intro hz
      rcases hz with hz|hz
      · exact hz (by rw [hg,hEval];exact hA (hSlab x _ hM))
      · exact hx.2 hz
    · rintro ⟨hk,hM⟩
      exact ⟨hk,fun hz=>hM (Or.inr hz)⟩
  apply actual_raw_ordinal_class_borel hB C.N C.t C.g (free A C) hFree β hβ _ Hs Ls F Ex G hG
  intro x
  have hlr:l<r:=by have hh:=D.lt x;rw [(hWin x).1,(hWin x).2] at hh;exact hh
  obtain ⟨l',r',δ,hl',hr',hδ,hWO,hFinite,V,hVo,hVx,H,hH,hExact,hInjH,hOrd⟩:=
    hAtlas x.val (hClean x.property) l r hlr.le (hSlab x)
  let W:=Icc (x.val-δ) (x.val+δ) ×ℂ Icc l' r'
  letI:=hFinite
  have hEnds:∀i,H i x.val≠l∧H i x.val≠r:=by
    intro i
    have hAt:∀t,H i x.val=t→∃j,D.g x t∈A.isle j\A.intr j:=by
      intro t he
      have hh:=(hExact x.val hVx t).2 ⟨i,he⟩
      rw [hEval]
      exact (hBoundary _ (hA (hWO hh.1))).1 hh.2
    obtain ⟨⟨i',hi',hi⟩,hr⟩:=hShoulder x
    constructor
    · intro he
      obtain ⟨j,hj,hNo⟩:=hAt l he
      have hEq:j=some i':=A.disj _ _ _ hj (A.sub _ hi)
      exact hNo (hEq.symm ▸ hi)
    · intro he
      obtain ⟨j,hj,hNo⟩:=hAt r he
      have hEq:j=none:=A.disj _ _ _ hj (A.sub _ hr)
      exact hNo (hEq.symm ▸ hr)
  obtain ⟨V',hV'o,hV'x,hSub,hStay⟩:=actual_fixed_window_branch_membership V hVo hVx hlr
    H (fun i=>(hH i).1) hEnds
  let V₁:=V'∩Ioo (x.val-δ) (x.val+δ)
  have hV₁o:IsOpen V₁:=hV'o.inter isOpen_Ioo
  have hV₁x:x.val∈V₁:=⟨hV'x,by constructor <;> linarith⟩
  have hV₁V:V₁⊆V:=inter_subset_left.trans hSub
  obtain ⟨N,s,hS,hAll,hSorted⟩:=actual_fixed_window_rank_atlas V' hV'x H
    (hInjH x.val hVx)
    (fun y hy i j hij=>hOrd y (hSub hy) i j (by rw [←(hH i).2,←(hH j).2];exact hij)) hStay
  let H':Fin N→ℝ→ℝ:=fun j=>H (s j)
  have hH':∀j,ContinuousOn (H' j) V₁:=fun j=>(hH (s j)).1.mono hV₁V
  let W₁:=Icc (x.val-δ) (x.val+δ) ×ℂ Icc l r
  have hW₁:W₁⊆O:=by
    intro z hz
    obtain ⟨hX,hY⟩:=Complex.mem_reProdIm.1 hz
    exact hWO (Complex.mem_reProdIm.2 ⟨hX,hl'.le.trans hY.1,hY.2.trans hr'.le⟩)
  have hExact':∀z∈V₁,∀t:ℝ,((z:ℂ)+(t:ℂ)*Complex.I∈W₁∧
      ∃j,q ((z:ℂ)+(t:ℂ)*Complex.I)∈A.isle j\A.intr j)↔∃j:Fin N,H' j z=t:=by
    intro z hz t
    have hX:z∈Icc (x.val-δ) (x.val+δ):=⟨hz.2.1.le,hz.2.2.le⟩
    constructor
    · rintro ⟨hw,hBdry⟩
      have hY:t∈Icc l r:=by simpa using (Complex.mem_reProdIm.1 hw).2
      have hw':(z:ℂ)+(t:ℂ)*Complex.I∈W:=by
        exact Complex.mem_reProdIm.2 ⟨by simpa using hX,by simpa using (show t∈Icc l' r' from ⟨hl'.le.trans hY.1,hY.2.trans hr'.le⟩)⟩
      exact ((hSorted z hz.1).2 t).1 ⟨hY,(hExact z (hV₁V hz) t).1 ⟨hw',(hBoundary _ (hA (hW₁ hw))).2 hBdry⟩⟩
    · intro he
      obtain ⟨hy,hA'⟩:=((hSorted z hz.1).2 t).2 he
      have hw:(z:ℂ)+(t:ℂ)*Complex.I∈W₁:=Complex.mem_reProdIm.2 ⟨by simpa using hX,by simpa using hy⟩
      exact ⟨hw,(hBoundary _ (hA (hW₁ hw))).1 ((hExact z (hV₁V hz) t).2 hA').2⟩
  obtain ⟨η,hη,hBall⟩:=Metric.isOpen_iff.1 hV₁o x.val hV₁x
  let ε:=min (η/2) (δ/2)
  have hε:0<ε:=lt_min (half_pos hη) (half_pos hδ)
  have hBlock:Icc (x.val-ε) (x.val+ε)⊆V₁:=by
    intro z hz
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq]
    have hh:|z-x.val|≤ε:=abs_le.2 ⟨by linarith [hz.1],by linarith [hz.2]⟩
    exact hh.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη))
  have hCoord:Icc (x.val-ε) (x.val+ε)⊆Icc (x.val-δ) (x.val+δ):=by
    have hh:ε≤δ:=(min_le_right _ _).trans (half_le_self hδ.le)
    exact Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨ε,hε,actual_trimmed_raw_local_block A Prim D C a b hFirst hLast hN ht hg q
    (hq.continuousOn.mono hW₁) (fun z hz=>hA (hW₁ hz)) hWin hEval V₁ H' hH' x
    (fun z hz=>(hSorted z hz.1).1) hExact' hε hBlock hCoord⟩
end GeneralMultibrot.ActualALPhysicalCleanOrdinalBorel
