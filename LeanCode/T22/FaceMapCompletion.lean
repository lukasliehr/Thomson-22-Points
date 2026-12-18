import T22.FaceMapAtlas

/- Adapted for the contact graph of 22 points from the corresponding T17 map proofs. -/

/-! Reroute each crossing of the new edge onto one side of the quadrilateral. -/

noncomputable section
open scoped Classical
namespace T22.Drawing.Atlas

variable {A : Atlas} {x u y v a b i j : Label}

def detour (x u y : Label) : Route → Route
  | [] => []
  | (i,j) :: L =>
    let r := detour x u y L
    if i = x ∧ j = y then (x,u)::(u,y)::r
    else if i = y ∧ j = x then (y,u)::(u,x)::r
    else (i,j)::r

theorem detour_flux (x u y : Label) (L : Route) (i : Label) :
    flux (detour x u y L) i = flux L i := by
  induction L with
  | nil => rfl
  | cons ij L ih =>
    rcases ij with ⟨k,l⟩
    simp only [detour]
    unfold flux at ih ⊢
    split_ifs with h k
    · rcases h with ⟨rfl,rfl⟩; simp only [List.map_cons,List.sum_cons,ih]; ring
    · rcases k with ⟨rfl,rfl⟩; simp only [List.map_cons,List.sum_cons,ih]; ring
    · simp only [List.map_cons,List.sum_cons,ih]

theorem wind_step (i j a b : Label) (L : Route) :
    wind ((i,j)::L) a b = mark i j a b + wind L a b := by simp [wind]

theorem mark_rev (i j a b : Label) : mark j i a b = -mark i j a b := by
  unfold mark; ring

theorem mark_zero (hn : ¬Diagonal x y a b) : mark x y a b = 0 := by
  have f : ¬(x = a ∧ y = b) := fun z => hn (Or.inl ⟨z.1.symm,z.2.symm⟩)
  have g : ¬(x = b ∧ y = a) := fun z => hn (Or.inr ⟨z.2.symm,z.1.symm⟩)
  simp only [mark,hit]
  by_cases hx : x = a
  · rw [if_pos hx,if_neg (fun e => f ⟨hx,e⟩)]
    by_cases hy : x = b
    · rw [if_neg (fun e => g ⟨hy,e⟩)]; ring
    · rw [if_neg hy]; ring
  · rw [if_neg hx]
    by_cases hy : x = b
    · rw [if_neg (fun e => g ⟨hy,e⟩)]; ring
    · rw [if_neg hy]; ring

theorem detour_wind (u : Label) (xy : x ≠ y) (L : Route) (a b : Label) :
    wind (detour x u y L) a b =
    wind L a b + wind L x y * (mark x u a b + mark u y a b - mark x y a b) := by
  induction L with
  | nil => simp [detour,wind]
  | cons ij L ih =>
    rcases ij with ⟨i,j⟩
    simp only [detour,wind_step]
    split_ifs with h k
    · rcases h with ⟨rfl,rfl⟩
      rw [wind_step,wind_step,ih,show mark i j i j = 1 by simp [mark,hit,xy]]; ring
    · rcases k with ⟨rfl,rfl⟩
      rw [wind_step,wind_step,ih,mark_rev u i a b,mark_rev j u a b,
        mark_rev j i a b,show mark i j j i = -1 by simp [mark,hit,xy]]
      ring
    · have e : ¬Diagonal i j x y := by
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact h ⟨rfl,rfl⟩
        · exact k ⟨rfl,rfl⟩
      rw [wind_step,ih,mark_zero e]; ring

theorem Cut.fits (s : A.Cut x u y v) {L : Route} (fit : (A.split x u y v).Fits L) :
    A.Fits (detour x u y L) := by
  induction L with
  | nil => simp [Fits,detour]
  | cons ij L ih =>
    rcases ij with ⟨i,j⟩
    have hr := ih (fun e he => fit e (List.mem_cons_of_mem _ he))
    have ht : A.edge i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x) :=
      fit (i,j) List.mem_cons_self
    simp only [detour]
    split_ifs with h k
    · simpa [Fits,s.old.a.edge,s.old.b.edge] using hr
    · simpa [Fits,s.reg.rev s.old.b.edge,s.reg.rev s.old.a.edge] using hr
    · simpa [Fits,ht.resolve_right (fun z => z.elim h k)] using hr

end T22.Drawing.Atlas

end

/-! Extend the face potential across a new diagonal.  The potential on
    x-u-y is shifted by its net flux, the potential on y-v-x is unchanged. -/

noncomputable section
open scoped Classical
namespace T22.Drawing.Atlas

variable {A : Atlas} {x u y v a b : Label}

def shifted (p : Label → Label → ℝ) (x u y : Label) (k : ℝ) (a b : Label) :=
  if a = x ∧ b = y then p x u
  else if a = y ∧ b = x then p x u - k
  else p a b - k * (hit x a * hit u b + hit u a * hit y b)

theorem wind_rev (L : Route) (a b : Label) : wind L b a = -wind L a b := by
  induction L with
  | nil => simp [wind]
  | cons ij L ih =>
    rcases ij with ⟨i,j⟩
    rw [wind_step,wind_step,ih]; unfold mark; ring

theorem shifted_old (p : Label → Label → ℝ) (k : ℝ) (hn : ¬ Diagonal x y a b) :
    shifted p x u y k a b = p a b - k * (hit x a * hit u b + hit u a * hit y b) := by
  rw [shifted,if_neg (fun z => hn (Or.inl z)),if_neg (fun z => hn (Or.inr z))]

theorem shifted_away (p : Label → Label → ℝ) (k : ℝ)
    (hn : ¬Diagonal x y a b) (hs : ¬Side x u y v a b) : shifted p x u y k a b = p a b := by
  have f : ¬(u = b ∧ x = a) := fun z => hs (Or.inl ⟨z.2.symm,z.1.symm⟩)
  have g : ¬(y = b ∧ u = a) := fun z => hs (Or.inr (Or.inl ⟨z.2.symm,z.1.symm⟩))
  rw [shifted_old _ _ hn]
  simp only [hit,mul_ite,mul_one,mul_zero,← ite_and,f,g,ite_false,add_zero,sub_zero]

namespace Cut
variable (s : A.Cut x u y v)
include s

theorem shift_jump {L : Route} {p : Label → Label → ℝ}
    (hp : ∀ i j, A.edge i j → p i j - p j i = wind (detour x u y L) i j)
    (e : (A.split x u y v).edge a b) :
    shifted p x u y (wind L x y) a b - shifted p x u y (wind L x y) b a = wind L a b := by
  have xy := (s.old.dist s.reg).2.1
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have t := hp _ _ e
    rw [detour_wind _ xy, mark_zero (s.not_diag e)] at t
    rw [shifted_old _ _ (s.not_diag e),shifted_old _ _ (s.not_diag (s.reg.rev e))]
    unfold mark at t
    linarith
  · simp [shifted,xy.symm]
  · rw [wind_rev L b a]; simp [shifted,xy.symm]

theorem shift_turn {k : ℝ} {p : Label → Label → ℝ}
    (hp : ∀ i j, A.edge i j → p i j = p j (A.turn i j))
    (e : (A.split x u y v).edge a b) :
    shifted p x u y k a b = shifted p x u y k b ((A.split x u y v).turn a b) := by
  by_cases hs : Side x u y v a b ∨ Diagonal x y a b
  · obtain ⟨xu,xy,xv,uy,uv,yv⟩ := s.old.dist s.reg
    have t₁ := hp _ _ s.old.a.edge
    have t₂ := hp _ _ s.old.b.edge
    have t₃ := hp _ _ s.old.c.edge
    rw [s.old.a.next] at t₁
    rw [s.old.b.next] at t₂
    rw [s.old.c.next] at t₃
    have t := s.new
    rcases hs with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) | (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp [shifted,hit,xu,xy,xv,uy,uv,yv,xu.symm,xy.symm,xv.symm,uy.symm,yv.symm,
        t.1.a.next,t.1.b.next,t.1.c.next,t.2.a.next,t.2.b.next,t.2.c.next,t₁,t₂,t₃]
  · have ha : A.edge a b := Or.resolve_right e (fun z => hs (Or.inr z))
    have hb := s.reg.post ha
    have hn : ¬ Side x u y v a b := fun z => hs (Or.inl z)
    rw [s.away ha hn,shifted_away _ _ (s.not_diag ha) hn,
      shifted_away _ _ (s.not_diag hb) (s.next_away ⟨ha,rfl⟩ hn)]
    exact hp _ _ ha

theorem sphere_split : (A.split x u y v).Sphere := by
  refine ⟨s.regular,?_⟩
  intro L fit h₀
  obtain ⟨p,hp⟩ := s.sphere.fill _ (s.fits fit) (fun i => (detour_flux _ _ _ L i).trans (h₀ i))
  exact ⟨shifted p x u y (wind L x y),fun _ _ e =>
    ⟨s.shift_turn (fun i j t => (hp i j t).1) e,s.shift_jump (fun i j t => (hp i j t).2) e⟩⟩

end Cut
end T22.Drawing.Atlas

end

/-! Each split retires exactly four quadrangular darts and replaces the
    chosen diagonal by an edge eligible for the reverse traversal. -/

noncomputable section
open Finset
open scoped Classical

namespace T22.Drawing.Atlas
variable {A : Atlas} {x u y v a b c d : Label}

def pending (A : Atlas) : Finset (Label × Label) :=
  univ.filter fun e => ∃ c d, A.Box e.1 e.2 c d

@[simp] theorem mem_pending : (a,b) ∈ A.pending ↔ ∃ c d, A.Box a b c d := by
  simp [pending]

def rim (x u y v : Label) : Finset (Label × Label) :=
  {(x,u),(u,y),(y,v),(v,x)}

@[simp] theorem mem_rim : (a,b) ∈ rim x u y v ↔ Side x u y v a b := by
  simp [rim,Side]

theorem Box.in_rim (q : A.Box x u y v) : rim x u y v ⊆ A.pending := by
  rintro ⟨a,b⟩ e
  rcases mem_rim.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_pending.mpr ⟨_,_,q⟩
  · exact mem_pending.mpr ⟨_,_,q.rot⟩
  · exact mem_pending.mpr ⟨_,_,q.rot.rot⟩
  · exact mem_pending.mpr ⟨_,_,q.rot.rot.rot⟩

def Removable (A : Atlas) (x y u v : Label) : Prop :=
  A.edge x y ∧ 5 ≤ (A.nbr x).card ∧ 5 ≤ (A.nbr y).card ∧
  A.nbr x ∩ A.nbr y = {u,v} ∧ ¬ A.edge u v

namespace Cut
variable (s : A.Cut x u y v)
include s

theorem pending_split :
    (A.split x u y v).pending = A.pending \ rim x u y v := by
  ext ⟨a,b⟩
  rw [mem_sdiff,mem_pending,mem_pending,mem_rim]
  constructor
  · rintro ⟨c,d,q⟩
    have away : ¬(Side x u y v a b ∨ Diagonal x y a b) := fun e =>
      let ⟨_,t⟩ := s.covered e; q.not_tri s.regular t
    have old : A.edge a b := Or.resolve_right q.a.edge (fun e => away (Or.inr e))
    rcases s.reg.short _ _ old with ⟨k,t⟩ | t
    · exact False.elim (q.not_tri s.regular (s.keep_tri t))
    · exact ⟨t,fun e => away (Or.inl e)⟩
  · rintro ⟨⟨c,d,q⟩,ha⟩
    exact ⟨c,d,s.keep_box q ha⟩

theorem pending_card :
    (A.split x u y v).pending.card + 4 = A.pending.card := by
  obtain ⟨xu,xy,xv,uy,uv,yv⟩ := s.old.dist s.reg
  have he : (rim x u y v).card = 4 := by simp [rim,xu,xy,xv,uy,uv,yv]
  rw [s.pending_split,←he,card_sdiff_add_card_eq_card s.old.in_rim]

theorem nbr_x : (A.split x u y v).nbr x = insert y (A.nbr x) := by
  ext i
  have xy := (s.old.dist s.reg).2.1
  simp [split,xy,or_comm]

theorem nbr_y : (A.split x u y v).nbr y = insert x (A.nbr y) := by
  ext i
  have xy := (s.old.dist s.reg).2.1
  simp [split,xy.symm,or_comm]

theorem more_x : ((A.split x u y v).nbr x).card = (A.nbr x).card + 1 := by
  rw [s.nbr_x,card_insert_of_notMem (fun e => s.old.diag s.reg (mem_nbr.mp e))]

theorem more_y : ((A.split x u y v).nbr y).card = (A.nbr y).card + 1 := by
  rw [s.nbr_y,card_insert_of_notMem (fun e => s.old.diag s.reg (s.reg.rev (mem_nbr.mp e)))]

theorem can_delete : (A.split x u y v).Removable x y u v := by
  have q := s.old
  obtain ⟨xu,xy,xv,uy,uv,yv⟩ := q.dist s.reg
  refine ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),?_,?_,?_,?_⟩
  · rw [s.more_x]; exact Nat.succ_le_succ (s.reg.degree _)
  · rw [s.more_y]; exact Nat.succ_le_succ (s.reg.degree _)
  · ext i
    rw [mem_inter,mem_nbr,mem_nbr,mem_insert,mem_singleton]
    refine ⟨fun z => s.at_diagonal z.1 z.2,?_⟩
    rintro (rfl|rfl)
    · exact ⟨Or.inl q.a.edge,Or.inl (s.reg.rev q.b.edge)⟩
    · exact ⟨Or.inl (s.reg.rev q.d.edge),Or.inl q.c.edge⟩
  · rintro (e|e|e)
    · exact q.rot.diag s.reg e
    · exact xu e.1.symm
    · exact uy e.1

end Cut
end T22.Drawing.Atlas

end

/-! A16. Every legal sequence of insertions defines a reverse traversal. -/

noncomputable section
open Finset
open scoped Classical
namespace T22.Drawing.Atlas
variable {A B T : Atlas} {x u y v a b c d : Label}

def degree (A : Atlas) (i : Label) := (A.nbr i).card
/-- A witness to all reverse deletions.  The stored Cut certifies that the
    remembered square exists, and the deleted pair has exactly two common
    neighbours. -/
inductive Reverse (T : Atlas) : Atlas → ℕ → Prop where
  | start : Reverse T T 0
  | erase {A : Atlas} {x u y v : Label} {n : ℕ} (c : A.Cut x u y v)
      (can : (A.split x u y v).Removable x y u v)
      (path : Reverse T (A.split x u y v) n) : Reverse T A (n+1)

def Pure (A : Atlas) : Prop := ∀ x u, A.edge x u → ∃ y, A.Tri x u y

theorem Sphere.complete {A : Atlas} (hs : A.Sphere) :
    ∃ T n, T.Sphere ∧ T.Pure ∧ A.pending.card = 4*n ∧ Reverse T A n := by
  by_cases he : A.pending = ∅
  · refine ⟨A,0,hs,?_,by simp [he],.start⟩
    intro x u e
    exact (hs.short x u e).resolve_right (fun q => by
      have := mem_pending.mpr q
      simp [he] at this)
  have choice : ∃ x u y v, A.Cut x u y v :=
    have ⟨⟨x,u⟩,hx⟩ := nonempty_iff_ne_empty.mpr he
    have ⟨y,v,q⟩ := mem_pending.mp hx
    (q.choose hs).elim (fun e => ⟨_,_,_,_,hs,e⟩) (fun e => ⟨_,_,_,_,hs,e⟩)
  obtain ⟨x,u,y,v,s⟩ := choice
  have hd : (A.split x u y v).pending.card < A.pending.card := by
    have := s.pending_card
    omega
  obtain ⟨T,n,hT,pT,e,r⟩ := s.sphere_split.complete
  exact ⟨T,n+1,hT,pT,by have := s.pending_card; omega,.erase s s.can_delete r⟩
termination_by A.pending.card

theorem Cut.still {i : Label} (_s : A.Cut x u y v) (h₁ : i ≠ x) (h₂ : i ≠ y) :
    (A.split x u y v).nbr i = A.nbr i := by
  ext j
  simp [split,h₁,h₂]

def surplus (A : Atlas) := ∑ i, (A.degree i - 6)

theorem Cut.deg (s : A.Cut x u y v) (i : Label) :
    (A.split x u y v).degree i =
    A.degree i + (if i=x then 1 else 0) + (if i=y then 1 else 0) := by
  have xy := (s.old.dist s.reg).2.1
  by_cases h : i=x
  · simp [degree,h,xy,s.more_x]
  by_cases k : i=y
  · simp [degree,k,xy.symm,s.more_y]
  simp [degree,s.still h k,h,k]

end T22.Drawing.Atlas

end
