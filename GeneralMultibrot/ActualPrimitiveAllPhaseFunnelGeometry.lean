/- Assemble actual pulled collars for ALL corrected cycle phases.
The canonical system separates exact physical lower halves; no
additional disjointness of approximate phase neighborhoods or
unproved symbolic identification. -/
module
public import GeneralMultibrot.ActualPrimitivePulledPhaseGeometry
public import GeneralMultibrot.ActualPrimitivePhysicalCycleIncidence
public import GeneralMultibrot.ActualPrimitiveFunnelPhysicalRoom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
open GeneralMultibrot.ActualPrimitivePulledPhaseGeometry
open GeneralMultibrot.ActualPrimitivePhysicalCycleIncidence
namespace GeneralMultibrot.ActualPrimitiveAllPhaseFunnelGeometry
set_option maxHeartbeats 3200000

/-- Literal phase frame fields after the actual signed covering
normalization and its quantitative low-band gain. -/
structure PhaseFrame {K:Set ℂ}{P P':ℂ→ℂ}{h a t s:ℝ}
    (F:ℂ→ℂ)(θ:ℂ→ℂ)(m:ℕ) where
  X:Set ℂ
  Q:ℂ→ℂ
  k:ℝ
  chart:UniversalEnd X (𝓝ˢ K) θ Q k
  tsmall:2*t≤k
  openX:IsOpen X
  avoids:X⊆Kᶜ
  near:∃V∈𝓝ˢ K,V\K⊆X
  locInj:∀u∈X,∃V:Set ℂ,IsOpen V∧u∈V∧InjOn F V
  T:ℂ→ℂ
  R:ℂ→ℂ
  J:ℂ→ℂ
  Tc:ContinuousOn T (S k)
  Rc:ContinuousOn R (S h)
  Tm:MapsTo T (S k) (S h)
  Rm:MapsTo R (S h) (S k)
  RT:∀z∈S k,R (T z)=z
  TR:∀z∈S h,T (R z)=z
  comm:∀z∈S k,P (T z)=F (Q z)
  Tper:∀z∈S k,∀n:ℤ,T (z+n)=T z+((m:ℤ)*n:ℤ)
  Rper:∀z∈S h,∀n:ℤ,R (z+((m:ℤ)*n:ℤ))=R z+n
  Tlow:∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(T z).im<ε
  Rlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(R z).im<ε
  Jcomm:∀z∈S k,P' (J z)=Q z
  Jlow:∀z∈S h,z.im≤s→J (R z)∈S a
  innerT:∀z∈S t,(T z).im<s

theorem actual_all_phase_funnel_geometry {d p:ℕ}(hd:2≤d)(hp:0<p)
    {F:ℂ→ℂ}(hF:Continuous F){K:Fin p→Set ℂ}{Y:Set ℂ}
    {N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys Y N P h)
    {φ θ:Fin p→ℂ→ℂ}(E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (B:∀i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
    (hC:∀i,IsCompact (K i))(hConn:∀i,IsPreconnected (K i))(hNon:∀i,(K i).Nonempty)
    (hY:∀i,Y⊆(K i)ᶜ)(hDis:∀i j,i≠j→Disjoint (K i) (K j))
    (hCycle:∀i,F^[i.val] ''K ⟨0,hp⟩=K i)
    (hRet:∀i,MapsTo (F^[p-i.val]) (K i) (K ⟨0,hp⟩))
    {s a t:ℝ}(hs:0<s)(hsh:s<h (some ⟨0,hp⟩)/2)(ha:0<a)(has:a<s)(ht:0<t)
    (C:∀i,PhaseFrame (K:=K i) (P:=P (some ⟨0,hp⟩)) (P':=P (some i))
      (h:=h (some ⟨0,hp⟩))
      (a:=if i.val=0 then a else h (some i)/2) (t:=t) (s:=s)
      (F^[p-i.val]) (θ i) (if i.val=0 then d else 1)):
    ∃U:Fin p→Set ℂ,∃V:Set ℂ,
      (∀i,TauCeti.IsJordanDomain (U i))∧TauCeti.IsJordanDomain V∧
      V=K ⟨0,hp⟩∪P (some ⟨0,hp⟩) ''S s∧
      frontier V=(fun v:ℝ=>P (some ⟨0,hp⟩) ((v:ℂ)+(s:ℂ)*I)) ''Icc 0 1∧
      (∀i,K i⊆U i)∧(∀i,MapsTo (F^[p-i.val]) (U i) V)∧
      (∀i,MapsTo (F^[p-i.val]) (frontier (U i)) (frontier V))∧
      closure (U ⟨0,hp⟩)⊆K ⟨0,hp⟩∪P (some ⟨0,hp⟩) ''S a∧
      (∀i,K i∪(C i).Q ''S t⊆U i)∧
      (∀i,∀z∈S t,∀w∈S t,(C i).Q z=(C i).Q w→∃n:ℤ,w=z+n)∧
      (∀i:Fin p,F^[i.val] '' U ⟨0,hp⟩⊆U i)∧
      (∀i:ℕ,0 < i→i < p→Disjoint (F^[i] ''U ⟨0,hp⟩) V):=by
  let i₀:Fin p:=⟨0,hp⟩
  let h₀:=h (some i₀)
  let P₀:=P (some i₀)
  have hFib:∀z∈S (h₀/2),∀w∈S (h₀/2),P₀ z=P₀ w→∃n:ℤ,w=z+n:=
    fun z hz w hw he=>actual_sys_half_fibers H (some i₀) hz hw he
  obtain ⟨V,hV,hVeq,hVfr,hKV⟩:=actual_sys_funnel_at H (some i₀)
    (hC i₀) (hConn i₀) (hNon i₀) (hY i₀) (E i₀) (B i₀) hs hsh
  let m:Fin p→ℕ:=fun i=>if i.val=0 then d else 1
  let U:Fin p→Set ℂ:=fun i=>K i∪(fun z:ℂ=>(C i).Q ((C i).R ((m i:ℂ)*z))) ''S (s/(m i:ℝ))
  have hGeom(i:Fin p):TauCeti.IsJordanDomain (U i)∧K i⊆U i∧
      MapsTo (F^[p-i.val]) (U i) V∧MapsTo (F^[p-i.val]) (frontier (U i)) (frontier V)∧
      closure (U i)⊆K i∪P (some i) ''S (if i.val=0 then a else h (some i)/2)∧
      K i∪(C i).Q ''S t⊆U i∧
      (∀z∈S t,∀w∈S t,(C i).Q z=(C i).Q w→∃n:ℤ,w=z+n):=by
    let D:=C i
    have hm:0<m i:=by dsimp[m];split_ifs<;>omega
    exact actual_pulled_phase_geometry hm (hC i) (hNon i) D.openX D.avoids D.chart (B i₀).af D.near D.locInj
      D.Tc D.Rc D.Tm D.Rm D.RT D.TR D.comm D.Tper D.Rper D.Tlow D.Rlow hFib
      hs hsh ht (by linarith[D.tsmall]) hVeq hVfr (hRet i) D.Jcomm D.Jlow D.innerT
  have hUlow:∀i:Fin p,U i⊆K i∪P (some i) ''S (h (some i)/2):=by
    intro i
    have hBound:(if i.val=0 then a else h (some i)/2)≤h (some i)/2:=by
      split_ifs with hi
      · have he:i=i₀:=Fin.ext hi
        simpa[he,i₀] using has.le.trans hsh.le
      · exact le_rfl
    have hSsub:S (if i.val=0 then a else h (some i)/2)⊆S (h (some i)/2):=fun z hz=>⟨hz.1,hz.2.trans_le hBound⟩
    exact subset_closure.trans ((hGeom i).2.2.2.2.1.trans
      (union_subset_union_right _ (image_mono hSsub)))
  have hVlow:V⊆K i₀∪P₀ ''S (h₀/2):=by
    rw[hVeq]
    exact union_subset_union_right _ (image_mono (fun z hz=>⟨hz.1,hz.2.trans hsh⟩))
  have hFavoid:∀i:Fin p,∀z∈frontier (U i),F^[p-i.val] z∉V:=by
    intro i z hz hIn
    have hFr: F^[p-i.val] z∈frontier V:=(hGeom i).2.2.2.1 hz
    exact hFr.2 (hV.isOpen.interior_eq.symm▸hIn)
  obtain ⟨hImgs,hPhase⟩:=actual_physical_cycle_incidence hp hF H hDis hY
    (fun i=>(hGeom i).1) hV.isOpen (fun i=>(hGeom i).2.1) (hNon i₀)
    hCycle (fun i=>(hGeom i).2.2.1) hFavoid hUlow hVlow
  refine ⟨U,V,fun i=>(hGeom i).1,hV,hVeq,hVfr,fun i=>(hGeom i).2.1,
    fun i=>(hGeom i).2.2.1,fun i=>(hGeom i).2.2.2.1,?_,
    fun i=>(hGeom i).2.2.2.2.2.1,fun i=>(hGeom i).2.2.2.2.2.2,hImgs,hPhase⟩
  simpa[i₀] using (hGeom i₀).2.2.2.2.1

end GeneralMultibrot.ActualPrimitiveAllPhaseFunnelGeometry
