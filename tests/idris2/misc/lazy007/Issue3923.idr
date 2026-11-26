delayLazyLazyUnit : Lazy (Lazy ())
delayLazyLazyUnit = ()

forceLazyLazyUnit : Lazy (Lazy ()) -> ()
forceLazyLazyUnit x = x

delayLazyLazyLazyUnit : Lazy (Lazy (Lazy ()))
delayLazyLazyLazyUnit = ()

forceLazyLazyLazyUnit : Lazy (Lazy (Lazy ())) -> ()
forceLazyLazyLazyUnit x = x

delayLazyLazyLazy : a -> Lazy (Lazy (Lazy a))
delayLazyLazyLazy x = x

delayLazyInf : a -> Lazy (Inf a)
delayLazyInf a = a

delayInfLazy : a -> Inf (Lazy a)
delayInfLazy a = a

forceLazyLazyLazy : Lazy (Lazy (Lazy a)) -> a
forceLazyLazyLazy x = x

forceLazyInf : Lazy (Inf a) -> a
forceLazyInf x = x

forceInfLazy : Inf (Lazy a) -> a
forceInfLazy x = x
