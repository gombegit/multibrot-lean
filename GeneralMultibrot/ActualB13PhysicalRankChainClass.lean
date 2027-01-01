/- All raw ranks of one genuine selected B8 disk give a
finite, ordered physical path class. The raw cap's actual
projection equals the original physical angle/equipotential
arc including BOTH preperiodic endpoints; the common disk
allows the arms to be compared to that literal cap chain. -/
module
public import GeneralMultibrot.ActualB13AuxiliaryCapFamilyLift
public import GeneralMultibrot.ActualB13FinitePhysicalCapTransport
public import GeneralMultibrot.ActualB13FiniteCapChains
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_relative_raw_cap_projected_exact {d m:ℕ}{c:ℂ}(hd:2≤d)
    {Y K:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    {p:ℂ→ℂ}{s:ℝ}(C:RelativePhysicalCapFamily (c:=c) hd A D p s m):
    ∀i:Fin m,EqOn ((A.Q∘D.φ∘p)∘C.cap i)
      (physicalRankCap hd c (C.x i) (C.y i) (C.U i) (C.V i) s) I₁:=by
  intro i t ht
  have hX:A.H (C.x i)∈A.C:=by rw[←A.HC];exact mem_image_of_mem _ (C.xMem i)
  have hY:A.H (C.y i)∈A.C:=by rw[←A.HC];exact mem_image_of_mem _ (C.yMem i)
  by_cases e:t=0
  · rw[e,physicalRankCap]
    simp only[if_pos rfl,Function.comp_apply,C.capStart,C.uPin,D.left _ (A.CD hX)]
    exact A.QH (A.KV (C.xMem i))
  by_cases e':t=1
  · rw[e',physicalRankCap]
    norm_num
    simp only[Function.comp_apply,C.capEnd,C.vPin,D.left _ (A.CD hY)]
    exact A.QH (A.KV (C.yMem i))
  have hI:t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne ht.1 (Ne.symm e),lt_of_le_of_ne ht.2 e'⟩
  simpa only[Function.comp_apply,physicalRankCap,e,e',if_false] using C.capPhysical i t hI

theorem actual_relative_raw_cap_arm_class {d m:ℕ}{c:ℂ}(hd:2≤d)
    {Y K:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    {p:ℂ→ℂ}{s:ℝ}(C:RelativePhysicalCapFamily (c:=c) hd A D p s m)
    {O:Set ℂ}
    (hΦ:ContinuousOn (A.Q∘D.φ∘p) 𝔻)(hMap:MapsTo (A.Q∘D.φ∘p) 𝔻 O)
    (i:Fin m){g h:ℝ→ℂ}{w:ℂ}(G:FullPath 𝔻 (C.u i) w g)(H:FullPath 𝔻 (C.v i) w h):
    Lnd O (join ((A.Q∘D.φ∘p)∘g) (reversePath ((A.Q∘D.φ∘p)∘h)))
      (physicalRankCap hd c (C.x i) (C.y i) (C.U i) (C.V i) s):=by
  have hC:FullPath 𝔻 (C.u i) (C.v i) (C.cap i):=⟨C.capCont i,C.capMap i,C.capStart i,C.capEnd i⟩
  exact (actual_same_disk_arms_cap_class hΦ hMap G H hC).congr (fun _ _=>rfl)
    (actual_relative_raw_cap_projected_exact hd A D C i)

/-- Each rank interval k→k+1 uses the same true adjacent
disk endpoint, with the final separately retained deck end.
No identification of that final end with the base lift is made. -/
def rawCapVertex {d m:ℕ}{c:ℂ}{hd:2≤d}{Y K:Set ℂ}{A:FilledEnd Y K}{b:ℂ}
    {D:DiskCoordinates A.D b}{p:ℂ→ℂ}{s:ℝ}(C:RelativePhysicalCapFamily (c:=c) hd A D p s m)(k:ℕ):ℂ:=
  if hk:k<m then C.u ⟨k,hk⟩ else if hm:0<m then C.v ⟨m-1,by omega⟩ else 0

def rawCapPath {d m:ℕ}{c:ℂ}{hd:2≤d}{Y K:Set ℂ}{A:FilledEnd Y K}{b:ℂ}
    {D:DiskCoordinates A.D b}{p:ℂ→ℂ}{s:ℝ}(C:RelativePhysicalCapFamily (c:=c) hd A D p s m)(k:ℕ):ℝ→ℂ:=
  if hk:k<m then C.cap ⟨k,hk⟩ else fun _=>0

theorem actual_rawCapVertex_mem {d m:ℕ}{c:ℂ}{hd:2≤d}{Y K:Set ℂ}{A:FilledEnd Y K}{b:ℂ}
    {D:DiskCoordinates A.D b}{p:ℂ→ℂ}{s:ℝ}(C:RelativePhysicalCapFamily (c:=c) hd A D p s m)(k:ℕ):
    rawCapVertex C k∈𝔻:=by
  unfold rawCapVertex
  split
  · exact C.uMem _
  · split
    · exact C.vMem _
    · exact mem_ball_self one_pos

theorem actual_raw_cap_ordered_edge {d m:ℕ}{c:ℂ}{hd:2≤d}{Y K:Set ℂ}{A:FilledEnd Y K}{b:ℂ}
    {D:DiskCoordinates A.D b}{p:ℂ→ℂ}{s:ℝ}(C:RelativePhysicalCapFamily (c:=c) hd A D p s m)
    {k:ℕ}(hk:k<m):
    FullPath 𝔻 (rawCapVertex C k) (rawCapVertex C (k+1)) (rawCapPath C k):=by
  have hEq:rawCapVertex C (k+1)=C.v ⟨k,hk⟩:=by
    unfold rawCapVertex
    split_ifs with h h'
    · exact (C.adjacent ⟨k,hk⟩ ⟨k+1,h⟩ rfl).2.1.symm
    · congr 1
      apply Fin.ext
      dsimp
      omega
    · omega
  rw[hEq]
  simp only[rawCapVertex,rawCapPath,dif_pos hk]
  exact ⟨C.capCont _,C.capMap _,C.capStart _,C.capEnd _⟩

theorem actual_raw_rank_interval_arm_class {d m:ℕ}{c:ℂ}{hd:2≤d}{Y K:Set ℂ}
    {A:FilledEnd Y K}{b:ℂ}{D:DiskCoordinates A.D b}{p:ℂ→ℂ}{s:ℝ}
    (C:RelativePhysicalCapFamily (c:=c) hd A D p s m){O:Set ℂ}
    (hΦ:ContinuousOn (A.Q∘D.φ∘p) 𝔻)(hMap:MapsTo (A.Q∘D.φ∘p) 𝔻 O)
    {i l:ℕ}(hRange:i+l≤m){g h:ℝ→ℂ}{w:ℂ}
    (G:FullPath 𝔻 (rawCapVertex C i) w g)
    (H:FullPath 𝔻 (rawCapVertex C (i+l)) w h):
    Lnd O (join ((A.Q∘D.φ∘p)∘g) (reversePath ((A.Q∘D.φ∘p)∘h)))
      (capChain ((A.Q∘D.φ∘p) (rawCapVertex C i))
        (fun j=>(A.Q∘D.φ∘p)∘rawCapPath C (i+j)) l):=
  actual_same_disk_arms_finite_cap_chain (fun j=>rawCapVertex C (i+j))
    (fun j=>rawCapPath C (i+j)) hΦ hMap (actual_rawCapVertex_mem C _) 
    (fun j hj=>by simpa only[Nat.add_assoc] using actual_raw_cap_ordered_edge C (show i+j<m by omega)) G H

end GeneralMultibrot.ActualNormalizedFilledEnd
