makeLazy : Type -> Type
makeLazy = Lazy

makeLazies : List Type -> List Type
makeLazies = map Lazy

makeLazies' : List Type -> List Type
makeLazies' xs = map Lazy xs

delay' : a -> Lazy a
delay' = Delay

force' : Lazy a -> a
force' = Force

mapDelay : List a -> List $ Lazy a
mapDelay = map Delay

mapDelay' : List a -> List $ Lazy a
mapDelay' xs = map Delay xs

data MyStream a = (::) a (Inf $ MyStream a)

replicate : a -> MyStream a
replicate x = x :: (Delay $ replicate x)
