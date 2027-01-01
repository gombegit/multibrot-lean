/- Genuine complete physical marked end system for every exact
finite full compact hole family in its true bounded simply
connected outer domain. Exterior charts, universal covers,
marked physical endpoint exhaustions and reflected ordinary
real coordinates are all constructed, not assumed separately. -/
module
public import GeneralMultibrot.CanonicalActualSharedInnerEnds
public import GeneralMultibrot.CanonicalOrdinaryReflection

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalActualSharedInnerEnds
noncomputable section
namespace GeneralMultibrot.ActualALPhysicalMarkedEndSystem
set_option maxHeartbeats 2000000

structure MarkedSystem {m:ℕ}(U:Set ℂ)(K:Fin m→Set ℂ) where
  φ:Fin m→ℂ→ℂ
  θ:Fin m→ℂ→ℂ
  P:Option (Fin m)→ℂ→ℂ
  h:Option (Fin m)→ℝ
  ext:∀i,ExteriorPair (K i) (φ i) (θ i)
  S:Sys (physicalDomain U K) (physicalF U K) P h
  conn:IsPreconnected (physicalDomain U K)
  exhaust:EndExhaustion (U:=U) (K:=K) P h
  outerTurn:Turn (P none) (h none) 1
  innerTurn:∀i,Turn (P (some i)) (h (some i)) (-1)
  Uend:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i))
  refl:∀i,ReflectedOrdinaryEnd (θ i) (P (some i)) (h (some i))

theorem actual_AL_physical_marked_end_system {m:ℕ}{U:Set ℂ}{K:Fin m→Set ℂ}
    (L:PhysicalHoles U K)(hUb:IsBounded U)(hUs:IsSimplyConnected U)
    (hconn:∀i,IsPreconnected (K i))(hfull:∀i,IsPreconnected (K i)ᶜ)(hn:∀i,(K i).Nontrivial):
    Nonempty (MarkedSystem U K):=by
  classical
  choose φ θ E using fun i=>exterior_pair_exists (L.compact i) (hconn i) (hfull i) (hn i)
  obtain ⟨P,h,S,hConn,hExhaust,hOut,hIn,Uend⟩:=actual_physical_marked_inner_system L hUb hUs hconn hfull hn E
  have hOutside(i:Fin m):physicalDomain U K⊆(K i)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.2 ⟨i,he⟩)
  let R(i:Fin m):ReflectedOrdinaryEnd (θ i) (P (some i)) (h (some i)):=Classical.choice
    (actual_ordinary_reflected_log (E i) (hOutside i) (Uend i))
  exact ⟨⟨φ,θ,P,h,E,S,hConn,hExhaust,hOut,hIn,Uend,R⟩⟩

end GeneralMultibrot.ActualALPhysicalMarkedEndSystem
