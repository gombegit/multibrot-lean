/- Exact simultaneous choice of all thin physical target contours
AFTER the original source metric neighborhoods have been fixed.
Each entire closed inverse disk lies in its own original buffer;
the primary correspondence and all original compact labels are exact. -/
module
public import GeneralMultibrot.ActualALSewnThinCoreMatching
public import GeneralMultibrot.ActualALSewnBufferedMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnSimultaneousMarks GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnThinCoreMatching GeneralMultibrot.ActualALSewnBufferedMarks
open GeneralMultibrot.ActualALSewnPhysicalDiskLabels GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALSewnFiniteBuffers GeneralMultibrot.ActualALThinIslandSeparation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnThinSetup
set_option maxHeartbeats 3800000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)
variable {Q:ZMod p→Set ℂ}(C:∀i,IslandData (τ:=τ) D (Q i))
variable (O:∀i,(C i).J→Set ℂ)
variable {X:Set ℂ}{θ P:ZMod p→ℂ→ℂ}{h ρ:ZMod p→ℝ}
variable (w:target R)

structure ThinSetup where
  r:ZMod p→ℝ
  M:LocalMarks (p:=p) (τ:=τ) D w
  hR:∀i,0<r i∧r i<h i/2∧r i<ρ i
  hJ:∀i,TauCeti.IsJordanDomain (M.V i)
  hJV:∀i,closure (M.V i)⊆B.D
  hVDis:Pairwise (Disjoint on fun i=>closure (M.V i))
  hV:∀i,M.V i=Q i∪P i '' S (r i)
  hFr:∀i,frontier (M.V i)=(fun t:ℝ=>P i ((t:ℂ)+(r i:ℂ)*I)) '' Icc 0 1
  hFReg:∀i,Disjoint (frontier (M.V i)) (punctures R)
  hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0
  hx:∀i,(M.x i:target R).val∈Q i
  matchDisk:Core D C≃Disk D w M
  diskLabel:∀j,ov D w M (matchDisk j)=j.1
  coreInside:∀j,(C j.1).C j.2⊆openDisk D w M (matchDisk j)
  diskBuffer:∀j,closedDisk D w M (matchDisk j)⊆O j.1 j.2
  primary:∀i,matchDisk ⟨i,(C i).primary⟩=dk D w M i (M.primary i)

theorem actual_buffered_thin_setup (hd:2≤d)(hCV:Disjoint Y' (criticalValueSet d c t))
    (hQD:∀i,Q i⊆B.D)(hQc:∀i,IsCompact (Q i))(hQconn:∀i,IsPreconnected (Q i))
    (hQn:∀i,(Q i).Nontrivial)(hQDis:Pairwise (Disjoint on Q))
    (hCnt:∀i,(punctures R∩Q i).encard≤τ)
    (hConn:∀i j,IsPreconnected ((C i).C j))(hOnto:∀i j,R.G '' (C i).C j=Q i)
    (hOo:∀i j,IsOpen (O i j))(hCO:∀i j,(C i).C j⊆O i j)
    (hX:∀i,X⊆(Q i)ᶜ){φ:ZMod p→ℂ→ℂ}
    (E:∀i,ExteriorPair (Q i) (φ i) (θ i))
    (U:∀i,UniversalEnd X (𝓝ˢ (Q i)) (θ i) (P i) (h i))
    (hρ:∀i,0<ρ i):
    Nonempty (ThinSetup (h:=h) (ρ:=ρ) (P:=P) D C O w):=by
  classical
  have hBuf(i:ZMod p):∃W:Set ℂ,IsOpen W∧Q i⊆W∧
      ∀S:Set ℂ,IsPreconnected S→S.Nonempty→S⊆A.D∩R.G⁻¹'W→
        ∃j,S⊆O i j∧S∩R.G⁻¹'(Q i)⊆(C i).C j:=by
    letI:Finite (C i).J:=(C i).finiteJ
    obtain ⟨O',hO',hCore,hSub,hDis,W,hW,hQW,hWB,hPre,hBuf⟩:=
      actual_sewn_prescribed_buffers R (hQD i) (C i).C (O i) (C i).sub
        (C i).compact (C i).disj (C i).all (hOo i) (hCO i)
    refine ⟨W,hW,hQW,fun S hSc hSn hS=>?_⟩
    obtain ⟨j,hSO,hSCore⟩:=hBuf S hSc hSn hS
    exact ⟨j,hSO.trans (hSub j),hSCore⟩
  choose W hWo hQW hBuf using hBuf
  obtain ⟨r,M,hr,hJ,hJV,hVW,hDis,hV,hFr,hFReg,hReg,hx,hPrim⟩:=
    actual_buffered_thin_marks D hd hCV Q hQD hQc hQconn hQn hQDis hCnt C hX E U hρ W hWo hQW w
  have hQV:∀i,Q i⊆M.V i:=fun i=> (hV i).symm▸subset_union_left
  obtain ⟨G,hG,hOpen,hClosed,hPrimary⟩:=actual_thin_core_matching D w M hd hJ hJV hReg hDis C hConn hOnto
    (fun i=>(hQn i).nonempty) hx hQV W O hVW hBuf hPrim
  exact ⟨⟨r,M,hr,hJ,hJV,hDis,hV,hFr,hFReg,hReg,hx,G,hG,hOpen,hClosed,hPrimary⟩⟩

end GeneralMultibrot.ActualALSewnThinSetup
